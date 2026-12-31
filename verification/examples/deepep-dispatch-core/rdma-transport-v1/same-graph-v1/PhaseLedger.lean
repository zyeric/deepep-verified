import Instance

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
open CommVerify CommVerify.EventGraph

namespace Phase
open CommVerify.Completion

/-- One reader warp has a single mbarrier at projected address zero.
The phase register is initially zero. It changes only after a successful
wait, including for consecutive tickets from different sources. -/
structure State where
  bar : Barrier := {address := 0}
  parity : Nat := 0
  previous : Option Nat := none
  deriving DecidableEq, Repr

/-- A contribution is the notification of one bulk operation, not one
notification per byte. The list denotes the distinct offsets served at
notification. Its order does not impose an execution order. -/
def contribute {n : Nat} (bytes : List (Fin n)) (b : Barrier) : Option Barrier :=
  if bytes.Nodup then some {b with completed := b.completed + bytes.length} else none

def charge (n : Nat) (bytes : List (Fin n)) (early : Bool) (b : Barrier) :=
  if early then (contribute bytes b).bind (fun t => t.arrive 0 n)
  else (b.arrive 0 n).bind (contribute bytes)

def hit (n : Nat) (bytes : List (Fin n)) (early : Bool) (s : State) : Option State := do
  let charged ← charge n bytes early s.bar
  let advanced ← charged.resolve
  let seen ← advanced.observe 0 s.parity
  return ⟨advanced,1 - s.parity,some seen⟩

def clean (k : Nat) : State := ⟨{address := 0, generation := k}, k % 2,
  if k = 0 then none else some (k-1)⟩

theorem readyCharge {n : Nat} {bytes : List (Fin n)} (unique : bytes.Nodup)
    (early : Bool) (k : Nat) :
    charge n bytes early (clean k).bar =
      some ⟨0,k,some n,bytes.length⟩ := by
  cases early <;> simp [charge,contribute,Barrier.arrive,unique,clean]

theorem observedAfter (k : Nat) :
    (Barrier.observe ⟨0,k+1,none,0⟩ 0 (k%2)) = some k := by
  unfold Barrier.observe
  split <;> simp_all <;> omega

theorem success {n : Nat} {bytes : List (Fin n)} (unique : bytes.Nodup)
    (full : bytes.length = n) (early : Bool) (k : Nat) :
    hit n bytes early (clean k) = some (clean (k+1)) := by
  unfold hit
  rw [readyCharge unique,full]
  have flip : 1 - k%2 = (k+1)%2 := by omega
  simp [Barrier.resolve,clean,observedAfter,flip]

-- A successful step cannot count a duplicate offset twice or leave
-- any byte unserved. Completion may occur before the single arrival.
theorem allServiced {n : Nat} {bytes : List (Fin n)} {early : Bool} {k : Nat} {s : State}
    (ok : hit n bytes early (clean k) = some s) :
    bytes.Nodup ∧ (∀ b, b ∈ bytes) ∧ s = clean (k+1) := by
  have nd : bytes.Nodup := by
    by_cases h : bytes.Nodup
    · exact h
    cases early <;> simp [hit,charge,contribute,clean,Barrier.arrive,h] at ok
  have len : bytes.length = n := by
    by_cases h : bytes.length = n
    · exact h
    have ne := Ne.symm h
    unfold hit at ok
    rw [readyCharge nd] at ok
    simp [Barrier.resolve,ne] at ok
  rw [success nd len] at ok
  refine ⟨nd,?_,(Option.some.inj ok).symm⟩
  intro b
  by_cases inside : b ∈ bytes
  · exact inside
  have bigger : (b :: bytes).Nodup := List.nodup_cons.mpr ⟨inside,nd⟩
  have small : (b :: bytes) ⊆ List.finRange n := by
    intro a _
    exact List.mem_finRange a
  have lim := bigger.length_le_of_subset small
  simp [len] at lim; omega

/-- none is a miss, some early is a hit. A successful step reads the
old parity, waits on the new barrier, flips the register, and only then
admits the next visit. -/
def tick (n : Nat) (a : Option Bool) (s : State) : Option State :=
  match a with
  | none => some s
  | some early => hit n (List.finRange n) early s

theorem walk (n k : Nat) (visits : List (Option Bool)) :
    replay (tick n) visits (clean k) =
      some (clean (k + (visits.filterMap id).length)) := by
  induction visits generalizing k with
  | nil => rfl
  | cons a tail ih =>
    cases a with
    | none => simpa [replay,tick] using ih k
    | some early =>
      have advanced := success (List.nodup_finRange n) List.length_finRange early k
      rw [replay]
      simp only [tick,advanced,Option.bind,ih]
      simp [Nat.add_comm,Nat.add_left_comm]

-- The hardware may perform the transactions on either side of arrive.
-- The selected ordering does not affect the outcome.
def prefixAt (n : Nat) (early : Nat → Bool) (k : Nat) :=
  replay (tick n) ((List.range k).map (fun i => some (early i))) {}

theorem prefixAt_ok (n : Nat) (early : Nat → Bool) (k : Nat) :
    prefixAt n early k = some (clean k) := by
  unfold prefixAt
  change replay (tick n) _ (clean 0) = _
  rw [walk]
  have eq : ∀ xs : List Nat,
      ((xs.map (fun i => some (early i))).filterMap id).length = xs.length := by
    intro xs
    simp
  rw [eq,List.length_range,Nat.zero_add]

-- Before both ingredients are present there is no phase change.
-- Signed outstanding bytes are negative when the notification wins.
theorem oneSided {n : Nat} (positive : 0 < n) (limit : n ≤ 1048575) (k : Nat) :
    ((clean k).bar.observe 0 (clean k).parity = none) ∧
    (((clean k).bar.arrive 0 n).bind Barrier.resolve = none) ∧
    ((contribute (List.finRange n) (clean k).bar).bind Barrier.resolve = none) ∧
    (-(1048575 : Int) ≤ -(n : Int) ∧ (n : Int) ≤ 1048575) := by
  have ne : n ≠ 0 := Nat.ne_of_gt positive
  simp [clean,Barrier.observe,Barrier.arrive,Barrier.resolve,contribute,
    List.nodup_finRange,ne]
  omega

#assert_proof_axioms oneSided
#assert_proof_axioms allServiced
#assert_proof_axioms walk
#assert_proof_axioms prefixAt_ok
end Phase

/-- A chronological interleaving of the two sources' hits for each warp.
The projection onto a single source retains that source's ticket order.
This permits more interleavings than the batch scheduler. A concrete
trace must keep each source batch together. The byte ledger alone does
not certify instruction legality (including the 16-byte granularity
and aligned operands). One-byte projections exercise the abstraction.
The order argument on the two primitive edges is the physical ordinal
in the interleaving, not a supplied generation on the projected ticket.

The mapping must cover all serviced bytes and carry the actual async
completion and successful wait edges into the same event graph. Multiple
byte offsets may share a service event. The hardware parity result, byte
budget, and reuse of this mbarrier are computed by the ledger. -/
structure Ledger {E : Type} (e : Execution E Nat) (offers : Fin 2 → Peer → Offers)
    (atPC : Fin 2 → Peer → Lane → Nat → E) where
  jobs : Peer → List (Fin 2 × Nat)
  covered : ∀ s r q, (traces (offers s r) 0).flatten[q]? = some true ↔ (s,q) ∈ jobs r
  unique : ∀ r, (jobs r).Nodup
  ordered : ∀ r, (jobs r).Pairwise (fun x y => x.1 = y.1 → x.2 < y.2)
  bytes : Nat
  positive : 0 < bytes
  limit : bytes ≤ 1048575
  service : Fin 2 → Peer → Nat → Fin bytes → E
  tx : Peer → Nat → E
  notify : ∀ (r : Peer) (g : Fin (jobs r).length) b, let z := (jobs r)[g]
    e.cause (service z.1 r z.2 b) (tx r g.val)
  resume : ∀ r (g : Fin (jobs r).length), let z := (jobs r)[g]
    e.cause (tx r g.val) (atPC z.1 r 0 (4*z.2+3))
  early : Peer → Nat → Bool := fun _ _ => false

namespace Ledger
variable {E : Type} {e : Execution E Nat} {offers : Fin 2 → Peer → Offers}
  {atPC : Fin 2 → Peer → Lane → Nat → E}
  (L : Ledger e offers atPC)

def payload (s : Fin 2) (r : Peer) (q : Nat) (u : E) :=
  (s,q) ∈ L.jobs r ∧ ∃ b, u = L.service s r q b

def stateAt (r : Peer) (k : Nat) : Phase.State :=
  (Phase.prefixAt L.bytes (L.early r) k).getD {}

def generation (s : Fin 2) (r : Peer) (q : Nat) :=
  (L.stateAt r ((L.jobs r).idxOf (s,q))).bar.generation

def observed (s : Fin 2) (r : Peer) (q : Nat) :=
  (L.stateAt r ((L.jobs r).idxOf (s,q)+1)).previous.getD 0

theorem indexed (r : Peer) (g : Fin (L.jobs r).length) :
    let z := (L.jobs r)[g]
    L.generation z.1 r z.2 = g.val ∧ L.observed z.1 r z.2 = g.val := by
  simp only [generation,observed,stateAt,Phase.prefixAt_ok,Option.getD_some]
  have atPos : (L.jobs r).idxOf ((L.jobs r)[g].1, (L.jobs r)[g].2) = g.val :=
    (L.unique r).idxOf_getElem g.val g.isLt
  rw [atPos]
  simp [Phase.clean]

theorem atHit (s : Fin 2) (r : Peer) (q : Nat)
    (hit : (traces (offers s r) 0).flatten[q]? = some true) :
    ∃ g : Fin (L.jobs r).length, (L.jobs r)[g] = (s,q) ∧
      L.generation s r q = g.val ∧ L.observed s r q = g.val := by
  have mem := (L.covered s r q).mp hit
  let g : Fin (L.jobs r).length := ⟨_,List.idxOf_lt_length_iff.mpr mem⟩
  have same : (L.jobs r)[g] = (s,q) := List.getElem_idxOf g.isLt
  refine ⟨g,same,?_⟩
  simpa only [same] using L.indexed r g

theorem issued (s : Fin 2) :
    ∀ r q, (traces (offers s r) 0).flatten[q]? = some true → ∃ u, L.payload s r q u :=
  fun r q hit => ⟨_,(L.covered s r q).mp hit,⟨0,L.positive⟩,rfl⟩

theorem serviced (s : Fin 2) :
    ∀ r q u, L.payload s r q u → (traces (offers s r) 0).flatten[q]? = some true ∧
      e.cause u (L.tx r (L.generation s r q)) := by
  rintro r q u ⟨mem,b,rfl⟩
  have hit := (L.covered s r q).mpr mem
  obtain ⟨g,src,gen,_⟩ := L.atHit s r q hit
  refine ⟨hit,?_⟩
  rw [gen]
  simpa only [src] using L.notify r g b

theorem waited (s : Fin 2) :
    ∀ r q, (traces (offers s r) 0).flatten[q]? = some true →
      L.observed s r q ≤ L.generation s r q ∧ L.generation s r q ≤ L.observed s r q + 1 ∧
      L.observed s r q % 2 = L.generation s r q % 2 ∧
      e.cause (L.tx r (L.observed s r q)) (atPC s r 0 (4*q+3)) := by
  intro r q hit
  obtain ⟨g,src,gen,obs⟩ := L.atHit s r q hit
  rw [gen,obs]
  refine ⟨Nat.le_refl _,Nat.le_succ _,rfl,?_⟩
  simpa only [src] using L.resume r g

#assert_proof_axioms indexed
#assert_proof_axioms issued
#assert_proof_axioms serviced
#assert_proof_axioms waited

-- The successor reuses this barrier only after observing the preceding
-- completion. No count, completion, or arrival from that phase survives.
theorem reuse (r : Peer) (g : Fin (L.jobs r).length) :
    let old := L.stateAt r g.val
    let next := L.stateAt r (g.val+1)
    Phase.tick L.bytes (some (L.early r g.val)) old = some next ∧
    next.previous = some old.bar.generation ∧
    next.bar.generation = old.bar.generation+1 ∧ next.parity = 1 - old.parity ∧
    next.bar.completed = 0 ∧ next.bar.expected = none := by
  simp only [stateAt,Phase.prefixAt_ok,Option.getD_some,Phase.tick]
  rw [Phase.success (List.nodup_finRange _) List.length_finRange]
  simp [Phase.clean]
  omega

theorem pending (r : Peer) (g : Fin (L.jobs r).length) :
    let old := L.stateAt r g.val
    old.bar.observe 0 old.parity = none ∧
    (old.bar.arrive 0 L.bytes).bind Completion.Barrier.resolve = none ∧
    (Phase.contribute (List.finRange L.bytes) old.bar).bind Completion.Barrier.resolve = none ∧
    (-(1048575 : Int) ≤ -(L.bytes : Int) ∧ (L.bytes : Int) ≤ 1048575) := by
  simp only [stateAt,Phase.prefixAt_ok,Option.getD_some]
  exact Phase.oneSided L.positive L.limit _

theorem distinct {s t : Fin 2} {r : Peer} {q j : Nat}
    (left : (traces (offers s r) 0).flatten[q]? = some true)
    (right : (traces (offers t r) 0).flatten[j]? = some true)
    (same : L.generation s r q = L.generation t r j) :
    (s,q) = (t,j) := by
  obtain ⟨a,x,ga,_⟩ := L.atHit s r q left
  obtain ⟨b,y,gb,_⟩ := L.atHit t r j right
  have eq : a = b := Fin.ext (by omega)
  subst b
  exact x.symm.trans y

theorem monotone {s : Fin 2} {r : Peer} {q j : Nat}
    (left : (traces (offers s r) 0).flatten[q]? = some true)
    (right : (traces (offers s r) 0).flatten[j]? = some true) (lt : q < j) :
    L.generation s r q < L.generation s r j := by
  obtain ⟨a,x,ga,_⟩ := L.atHit s r q left
  obtain ⟨b,y,gb,_⟩ := L.atHit s r j right
  rcases Nat.lt_trichotomy a.val b.val with inc | eq | dec
  · omega
  · have same := L.distinct left right (by omega)
    simp at same
    omega
  · have order := List.pairwise_iff_getElem.mp (L.ordered r) _ _ b.isLt a.isLt dec
    change ((L.jobs r)[b].1 = (L.jobs r)[a].1 → (L.jobs r)[b].2 < (L.jobs r)[a].2) at order
    rw [x,y] at order
    exact (Nat.not_lt_of_ge (Nat.le_of_lt lt) (order rfl)).elim

-- Reusing a protocol state and ordering physical instructions are
-- separate obligations. In the latter, the leader issues the next
-- operation only after returning from the previous successful wait.
-- The issue precedes service in time. This is deliberately NOT a
-- generic visibility edge across proxies.
structure Reissue {A : Type} (p : Program E A Nat) (stamp : E → Nat) where
  issue : Peer → Nat → E
  po : ∀ r (g j : Fin (L.jobs r).length), g.val+1 = j.val →
    let z := (L.jobs r)[g]
    p.programOrder (atPC z.1 r 0 (4*z.2+3)) (issue r j.val)
  start : ∀ r (j : Fin (L.jobs r).length) b, let z := (L.jobs r)[j]
    stamp (issue r j.val) < stamp (L.service z.1 r z.2 b)

theorem beforeNext {A : Type} {p : Program E A Nat}
    (h : Consistent p e) {stamp : E → Nat} (mono : ∀ {a b}, e.cause a b → stamp a < stamp b)
    (re : Reissue L p stamp) (r : Peer)
    (g j : Fin (L.jobs r).length) (consecutive : g.val+1 = j.val) :
    let x := (L.jobs r)[g]
    let y := (L.jobs r)[j]
    ∀ b c, stamp (L.service x.1 r x.2 b) < stamp (L.service y.1 r y.2 c) := by
  intro x y b c
  exact Nat.lt_trans (mono (h.causeTrans (L.notify r g b) (h.causeTrans (L.resume r g)
    (h.programOrderCausal (re.po r g j consecutive))))) (re.start r j c)

#assert_proof_axioms pending
#assert_proof_axioms reuse
#assert_proof_axioms distinct
#assert_proof_axioms monotone
#assert_proof_axioms beforeNext
end Ledger

namespace PhaseExample
-- A satisfiability witness for the projected TMA events (opaque
-- operations, not a proof of data values). The two source projections
-- are [hit, miss] then [hit], and [miss, hit]. The second source interposes
-- between the two hits of source zero, so parity repeats.
def ranges (s : Fin 2) (_ : Peer) : Offers :=
  expand (if s = 0 then [[true,false],[true]] else [[false,true]])

def positions : List (Fin 2 × Nat) := [(0,0),(1,1),(0,2)]

def rank (s : Fin 2) (q : Nat) := positions.idxOf (s,q)

abbrev Point := Peer × Nat

def lt (x y : Point) : Prop := x.1 = y.1 ∧ x.2 < y.2

def graph : Execution Point Nat where
  readsFrom x := x
  readValue _ := 0
  coherence _ _ := False
  cause := lt

def program : Program Point Nat Nat where
  access _ := .other
  address _ := 0
  writeValue _ := 0
  programOrder := lt
  release _ := False
  acquire _ := False
  scopeCompatible _ _ := False
  initializes _ := False

theorem consistent : Consistent program graph := by
  constructor
  · intro _ h; contradiction
  · intro _ h; contradiction
  · intro _ h; contradiction
  · exact fun h => h
  · intro _ h; contradiction
  · exact fun a b => ⟨a.1.trans b.1,Nat.lt_trans a.2 b.2⟩
  · intro x h; exact Nat.lt_irrefl _ h.2
  · intro _ _ no; exact no.elim
  · intro _ _ _ no; exact no.elim
  · intro _ no; exact no
  · intro _ _ no; contradiction
  · intro _ _ no; contradiction
  · intro _ _ no; contradiction
  · intro _ _ _ back; cases back <;> contradiction

def pc (s : Fin 2) (r : Peer) (_ : Lane) (i : Nat) : Point := (r,100*rank s (i/4) + 40)

def demo : Ledger graph ranges pc where
  jobs _ := positions
  covered := by
    intro s r q
    change (traces (ranges s 0) 0).flatten[q]? = some true ↔ (s,q) ∈ positions
    by_cases h : q < 3
    · have small : ∀ i : Fin 2, ∀ j : Fin 3,
          (traces (ranges i 0) 0).flatten[j.val]? = some true ↔ (i,j.val) ∈ positions := by
        decide +kernel
      exact small s ⟨q,h⟩
    have cap : ∀ i : Fin 2, (traces (ranges i 0) 0).flatten.length ≤ 3 := by decide +kernel
    rw [List.getElem?_eq_none (Nat.le_trans (cap s) (Nat.le_of_not_lt h))]
    simp [positions]
    omega
  unique _ := by decide +kernel
  ordered _ := by decide +kernel
  bytes := 16
  positive := by decide
  limit := by decide
  service s r q b := (r,100*rank s q + 10 + b.val)
  tx r i := (r,100*i + 32)
  notify := by
    intro r g b
    have pos : rank positions[g].1 positions[g].2 = g.val :=
      (by decide +kernel : positions.Nodup).idxOf_getElem g.val g.isLt
    simp only [graph,lt,pos]
    exact ⟨trivial,by omega⟩
  resume := by
    intro r g
    have pos : rank positions[g].1 positions[g].2 = g.val :=
      (by decide +kernel : positions.Nodup).idxOf_getElem g.val g.isLt
    simp only [graph,lt,pc]
    rw [show (4*positions[g].2+3)/4 = positions[g].2 by omega,pos]
    exact ⟨trivial,by omega⟩
  early _ g := g == 1

def again : Ledger.Reissue demo program Prod.snd where
  issue r i := (r,100*i+1)
  po := by
    intro r g j eq
    change Fin positions.length at g j
    have pos : rank positions[g].1 positions[g].2 = g.val :=
      (by decide +kernel : positions.Nodup).idxOf_getElem g.val g.isLt
    simp only [program,lt,pc,demo]
    rw [show (4*positions[g].2+3)/4 = positions[g].2 by omega,pos]
    exact ⟨trivial,by omega⟩
  start := by
    intro r j b
    change Fin positions.length at j
    have pos : rank positions[j].1 positions[j].2 = j.val :=
      (by decide +kernel : positions.Nodup).idxOf_getElem j.val j.isLt
    simp only [demo,pos]
    omega

theorem nonempty :
    demo.generation 1 0 1 = 1 ∧ demo.observed 0 0 2 = 2 ∧
    (demo.service 1 0 1 (15 : Fin 16)).2 < (demo.service 0 0 2 (0 : Fin 16)).2 := by
  exact ⟨(demo.indexed 0 (1 : Fin 3)).1,(demo.indexed 0 (2 : Fin 3)).2,
    demo.beforeNext consistent (stamp:=Prod.snd) (fun h => h.2) again 0 (1 : Fin 3) (2 : Fin 3) rfl (15 : Fin 16) (0 : Fin 16)⟩

theorem stale :
    demo.observed 0 0 2 % 2 = demo.generation 0 0 0 % 2 ∧
    demo.observed 0 0 2 ≠ demo.generation 0 0 0 := by
  have old : demo.generation 0 0 0 = 0 := (demo.indexed 0 (0 : Fin 3)).1
  rw [nonempty.2.1,old]
  decide

theorem miss :
    replay (Phase.tick 16) [none,some true,none,some false,none] {} = some (Phase.clean 2) := by
  decide +kernel

theorem reject :
    Phase.hit 2 [0,0] true {} = none ∧
    Phase.hit 2 [0] false {} = none ∧
    Phase.hit 2 [0,1] false {parity := 1} = none := by decide +kernel

#assert_proof_axioms nonempty
#assert_proof_axioms stale
#assert_proof_axioms miss
#assert_proof_axioms reject
end PhaseExample
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
