import Stream
import DeviceRows

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Device
open CommVerify.EventGraph Prehead

-- Count positions actually traversed. The offer remains the unshortened
-- end even if the second hit cuts off the traversal before that end.
def steps (b : List Ballot) := inspect 2 (b.map (fun f => f 0))

def offered : Offers → Nat → Nat
  | [], _ => 0
  | b::bs, q =>
      if q < (steps b).length then b.length
      else (steps b).length + offered bs (q-(steps b).length)

theorem limited (l : List Bool) (k : Nat) : (inspect k l).length ≤ l.length := by
  induction l generalizing k with
  | nil => simp [inspect]
  | cons a l ih =>
    cases k with
    | zero => simp [inspect]
    | succ k => exact Nat.succ_le_succ (ih _)

theorem guard (batches : Offers) (q : Nat) (h : q < (traces batches 0).flatten.length) :
    q < offered batches q := by
  induction batches generalizing q with
  | nil => simp [traces,runLane] at h
  | cons b bs ih =>
    change q < ((steps b)::traces bs 0).flatten.length at h
    simp only [List.flatten_cons,List.length_append] at h
    rw [offered]
    split
    · rename_i lt
      have le : (steps b).length ≤ b.length := by
        unfold steps; simpa using limited (b.map (fun f => f 0)) 2
      exact Nat.lt_of_lt_of_le lt le
    · have tail := ih (q - (steps b).length) (by omega)
      omega

def fields (cached : Bool) := 96 * 16 + 8 + (if cached then 0 else 4*8)
def width (cached : Bool) := ((fields cached + 15) / 16) * 16

theorem padding (cached : Bool) : fields cached + 8 = width cached ∧ width cached ≤ 1048575 := by
  cases cached <;> decide +kernel

-- Input to one side. Binds the source's actual retained acquire to the
-- offer (not the truncated end). The assigned event can repeat.
structure Ingress {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
    {hs : List Nat} {ss : Reports}
    (f : Forward (columnsOf hs) p e) (t : Return (columnsOf hs) (entries ss) p e) where
  shared : Shared p e f t (operands ss)
  tail : Tail hs.length p
  value : ∀ r q, q < hs.length →
    e.readValue (tail.poll r q) % 4294967296 = offered (f.offers r) q
  transfer : ∀ r q, q < hs.length → Crossing p e (tail.poll r q) (inspectAt f r q)

-- A fulfilled conclusion identifies the precise release for the poll
-- filling a possibly reused tail register, including a clipped last pair.
def Bound {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
    {hs : List Nat} {ss : Reports}
    (f : Forward (columnsOf hs) p e) (t : Return (columnsOf hs) (entries ss) p e)
    (incoming : Ingress (ss:=ss) f t) :=
  ∀ r q, q < hs.length → e.readsFrom (incoming.tail.poll r q) =
    incoming.tail.signal ((offered (f.offers r) q - 1) / 2)

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
  {hs : List Nat} {ss : Reports} {bs : List Ranges}
  {f : Forward (columnsOf hs) p e} {t : Return (columnsOf hs) (entries ss) p e}
  (incoming : Ingress (ss:=ss) f t)

theorem passes (r : Peer) (q : Nat) (lt : q < hs.length) : incoming.tail.passes e r q := by
  unfold Tail.passes
  rw [incoming.value r q lt]
  exact guard _ q (by rw [f.length]; exact lt)

theorem matched (ok : Consistent p e) : Bound (ss:=ss) f t incoming := by
  intro r q lt
  obtain ⟨i,hi,_,rf,v,_⟩ := incoming.tail.identify ok r q lt (passes incoming r q lt)
  have found := incoming.value r q lt
  have small := incoming.tail.small
  rw [v,Nat.mod_eq_of_lt (show limit hs.length i < 4294967296 by unfold limit; omega)] at found
  rw [rf,← found,show (limit hs.length i - 1)/2 = i by unfold limit; omega]

def assemble (check : Fits hs ss bs) (same : f.offers = peerRanges bs)
    (ok : Consistent p e) (rank : E → Nat) (mono : ∀ {a b}, e.cause a b → rank a < rank b) :
    Run f t (operands ss) where
  shared := incoming.shared
  ok := ok
  small := check.1
  valid := by rw [same]; exact check.2.2.1
  folded := check.2.1
  room := check.2.2.2.1
  size := by simp [columnsOf]
  tail := incoming.tail
  pass := passes incoming
  transfer := incoming.transfer
  stamp := rank
  mono := mono

-- The two sides are explicitly parameterized by a *single* program,
-- execution, ledger, and order of cuts.
def Side {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
    (p : Program E A Nat) (L : Ledger e offers pc) (rank : E → Nat)
    (issues : Peer → Nat → E) (cached : Bool) (s : Fin 2) (hs : List Nat) (ss : Reports) :=
  ∀ (a : Sites (columnsOf hs) p e offers pc s)
    (t : Return (columnsOf hs) (entries ss) p e)
    (feed : Ingress (ss:=ss) (a.forward L) t),
    Bound (ss:=ss) (a.forward L) t feed ∧
    ∃ x : Run (a.forward L) t (operands ss), x.tail = feed.tail ∧ x.stamp = rank ∧
      x.shared = feed.shared ∧
      ∀ z : Stream a L t (operands ss), z.x = x → z.fields = fields cached → z.again.issue = issues → z.Result

-- Primitive per-warp events remain external. Coverage, uniqueness,
-- order, byte count and ordinal-to-ticket assignment do not.
structure Transfers (e : Execution E Nat) (pc : Fin 2 → Peer → Lane → Nat → E)
    (rows : Rows) (cached : Bool) where
  service : Fin 2 → Peer → Nat → Fin (width cached) → E
  tx : Peer → Nat → E
  early : Peer → Nat → Bool
  notify : ∀ r (g : Fin (jobs rows r).length) b, let z := (jobs rows r)[g]
    e.cause (service z.1 r z.2 b) (tx r g.val)
  resume : ∀ r (g : Fin (jobs rows r).length), let z := (jobs rows r)[g]
    e.cause (tx r g.val) (pc z.1 r 0 (4*z.2+3))

def build {bl br : List Ranges} {rows : Rows} {cached : Bool}
    {pc : Fin 2 → Peer → Lane → Nat → E} (pair : Checked bl br rows)
    (events : Transfers e pc rows cached) : Ledger e (route bl br) pc where
  jobs := jobs rows
  covered := pair.covered
  unique := pair.unique
  ordered := pair.ordered
  bytes := width cached
  positive := by cases cached <;> decide +kernel
  limit := (padding cached).2
  service := events.service
  tx := events.tx
  notify := events.notify
  resume := events.resume
  early := events.early

def Joint (cached : Bool) (hl hr : List Nat) (sl sr : Reports)
    (bl br : List Ranges) (rows : Rows) :=
  ∀ {E A : Type} (p : Program E A Nat) (e : Execution E Nat)
    (pc : Fin 2 → Peer → Lane → Nat → E) (events : Transfers e pc rows cached)
    (rank : E → Nat) (issues : Peer → Nat → E), Consistent p e → (∀ {a b}, e.cause a b → rank a < rank b) →
    ∃ L : Ledger e (route bl br) pc, L.jobs = jobs rows ∧ L.bytes = width cached ∧
    L.tx = events.tx ∧ HEq L.service events.service ∧ L.early = events.early ∧
    Side p L rank issues cached 0 hl sl ∧ Side p L rank issues cached 1 hr sr ∧
    ∀ r (g : Fin (log rows r).length), let z := (log rows r)[g]
      L.generation z.src r z.ticket = z.ordinal ∧ L.observed z.src r z.ticket = z.ordinal ∧
      recorded r z g.val

theorem joinRows {cached : Bool} {hl hr : List Nat} {sl sr : Reports}
    {bl br : List Ranges} {rows : Rows}
    (left : Fits hl sl bl) (right : Fits hr sr br) (pair : Checked bl br rows) :
    Joint cached hl hr sl sr bl br rows := by
  intro E A p e pc events rank issues ok mono
  let L := build pair events
  refine ⟨L,rfl,rfl,rfl,HEq.rfl,rfl,?_,?_,generation pair L rfl⟩
  · intro a t feed
    exact ⟨matched feed ok,assemble feed left rfl ok rank mono,rfl,rfl,rfl,fun z _ _ _ => z.closeStream⟩
  · intro a t feed
    exact ⟨matched feed ok,assemble feed right rfl ok rank mono,rfl,rfl,rfl,fun z _ _ _ => z.closeStream⟩

#assert_proof_axioms guard
#assert_proof_axioms padding
#assert_proof_axioms matched
#assert_proof_axioms assemble
#assert_proof_axioms build
#assert_proof_axioms joinRows
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Device
