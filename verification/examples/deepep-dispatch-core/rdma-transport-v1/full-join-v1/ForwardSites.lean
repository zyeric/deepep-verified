import Prehead

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin
open CommVerify.EventGraph Prehead

abbrev Lane := Fin 32
abbrev Ballot := Lane → Bool
abbrev Offers := List (List Ballot)

-- Each offer is the loop range selected by the two source shuffles.
-- The TMA path stops the batch immediately after the second routed token.
def inspect : Nat → List Bool → List Bool
  | _, [] => []
  | 0, _ => []
  | k+1, bit::rest => bit :: inspect (if bit then k else k+1) rest

def runLane (leader : Lane → Lane) (lane : Lane) (offers : Offers) :=
  offers.map fun xs => inspect 2 (xs.map fun v => v (leader lane))

def traces (offers : Offers) (lane : Lane) := runLane (fun _ => 0) lane offers

def ends : List (List Bool) → List Nat
  | [] => []
  | b::bs => b.length :: (ends bs).map (b.length + ·)

def reaches (n : Nat) (v : Operand) (bs : List (List Bool)) :=
  match v with
  | none => bs.flatten.length = n
  | some k => k ∈ ends bs

-- All 32 members at entry, no trap, successful waits, the same shuffle
-- arguments and a single selected producer. No agreement of other lane
-- values is assumed. Equality includes every hit, skip and early exit.
theorem uniform (lead : Lane → Lane) (constant : ∀ i, lead i = lead 0)
    (xs : Offers) (i : Lane) : runLane lead i xs = runLane lead 0 xs := by
  simp only [runLane, constant i]

theorem together (xs : Offers) (i : Lane) :
    traces xs i = traces xs 0 :=
  uniform _ (fun _ => rfl) xs i

theorem divergent :
    let choices : Ballot := fun i => decide (i.val = 0)
    let xs := [[choices,choices,choices]]
    ends (runLane id 0 xs) = [2] ∧ ends (runLane id 1 xs) = [3] := by
  decide +kernel

def epoch (n : Nat) : Operand → Nat
  | some k => 4*k
  | none => 4*n+2

-- Per-warp program indices in one source projection. The other source
-- may be interleaved. Only live indices are required to denote events.
inductive Live (n : Nat) (bs : List (List Bool)) (owner i : Lane) : Nat → Prop where
  | mask (q : Nat) : q < bs.flatten.length → i = 0 → Live n bs owner i (4*q+2)
  | wait (q : Nat) : bs.flatten[q]? = some true → i = 0 → Live n bs owner i (4*q+3)
  | join (v : Operand) : reaches n v bs → Live n bs owner i (epoch n v)
  | publish (v : Operand) : reaches n v bs →
      i = (if v.isSome then owner else 0) → Live n bs owner i (epoch n v+1)

variable {E A : Type} {m : Group} {xs : List Entry}
  {p : Program E A Nat} {e : Execution E Nat}

structure Forward (m : Group) (p : Program E A Nat) (e : Execution E Nat) where
  owner : Lane
  offers : Peer → Offers
  length : ∀ r, (traces (offers r) 0).flatten.length = m.count
  atPC : Peer → Lane → Nat → E
  po : ∀ r i a b, Live m.count (traces (offers r) i) owner i a →
    Live m.count (traces (offers r) i) owner i b → a < b →
    p.programOrder (atPC r i a) (atPC r i b)
  -- Project the matched barrier in the handoff direction only. The reader's
  -- position is its arrival, other lanes denote departures. Never order
  -- the same two positions both ways.
  sync : ∀ r v, (∀ i, reaches m.count v (traces (offers r) i)) →
    ∀ j, (0 : Lane) ≠ j → e.cause (atPC r 0 (epoch m.count v)) (atPC r j (epoch m.count v))
  payload : Peer → Nat → E → Prop
  maskRead : ∀ r q, q < m.count → p.access (atPC r 0 (4*q+2)) = .read
  -- No vacuous TMA set on hits. Actual memory operations may be
  -- projected as opaque events, not ordinary same-width generic reads.
  issued : ∀ r q, (traces (offers r) 0).flatten[q]? = some true →
    ∃ u, payload r q u
  -- Per-warp generation across both sources, not the ticket number.
  generation : Peer → Nat → Nat
  tx : Peer → Nat → E
  observed : Peer → Nat → Nat
  serviced : ∀ r q u, payload r q u →
    (traces (offers r) 0).flatten[q]? = some true ∧
    e.cause u (tx r (generation r q))
  -- The single live phase and the preceding phase are the only
  -- candidates. A parity test alone is insufficient after two flips.
  waited : ∀ r q, (traces (offers r) 0).flatten[q]? = some true →
    observed r q ≤ generation r q ∧ generation r q ≤ observed r q + 1 ∧
    observed r q % 2 = generation r q % 2 ∧
    e.cause (tx r (observed r q)) (atPC r 0 (4*q+3))

namespace Forward
variable (f : Forward m p e)

theorem complete (h : Consistent p e) (r : Peer) (q : Nat) (u : E) (use : f.payload r q u) :
    (traces (f.offers r) 0).flatten[q]? = some true ∧ e.cause u (f.atPC r 0 (4*q+3)) := by
  obtain ⟨hit,served⟩ := f.serviced r q u use
  obtain ⟨prior,bound,same,edge⟩ := f.waited r q hit
  rw [show f.observed r q = f.generation r q by omega] at edge
  exact ⟨hit,h.causeTrans served edge⟩

#assert_proof_axioms complete

def writer (v : Operand) : Lane := if v.isSome then f.owner else 0

def publication (r : Peer) (v : Operand) :=
  f.atPC r (f.writer v) (epoch m.count v+1)

def cut (r : Peer) (q : Nat) (u : E) :=
  (q < m.count ∧ u = f.atPC r 0 (4*q+2)) ∨
  ((traces (f.offers r) 0).flatten[q]? = some true ∧ u = f.atPC r 0 (4*q+3))

def actual (r : Peer) (q : Nat) (u : E) :=
  (q < m.count ∧ u = f.atPC r 0 (4*q+2)) ∨ f.payload r q u

theorem allLanes (r : Peer) (v : Operand)
    (h : reaches m.count v (traces (f.offers r) 0)) :
    ∀ i, reaches m.count v (traces (f.offers r) i) := by
  intro i
  rwa [together]

theorem join (d : MapToEvents m xs p e) (uses : d.uses = f.cut)
    (pub : d.pub = f.publication)
    (valid : ∀ x ∈ xs, ∀ r, reaches m.count (d.operand x r) (traces (f.offers r) 0)) :
    Joins d := by
  constructor
  intro x hx r q u used lt
  let v := d.operand x r
  let b := epoch m.count v
  have matchAll := f.allLanes r v (valid x hx r)
  rw [uses] at used
  rw [pub]
  refine ⟨f.atPC r 0 b, f.atPC r (f.writer v) b, ?_, ?_, ?_⟩
  · have bound : 4*q+3 < b := by
      change q < v.getD m.count at lt
      unfold b
      cases eqv : v <;> simp [eqv,epoch] at lt ⊢ <;> omega
    rcases used with ⟨inside,rfl⟩ | ⟨hit,rfl⟩
    · exact f.po r 0 _ _ (.mask q (by rwa [f.length]) rfl) (.join v (matchAll 0)) (by omega)
    · exact f.po r 0 _ _ (.wait q hit rfl) (.join v (matchAll 0)) bound
  · by_cases eq : (0 : Lane) = f.writer v
    · exact .inl (congrArg (fun i => f.atPC r i b) eq)
    · exact .inr (f.sync r v matchAll _ eq)
  · exact f.po r (f.writer v) _ _ (.join v (matchAll _))
      (.publish v (matchAll _) rfl) (Nat.lt_succ_self b)

#assert_proof_axioms allLanes
#assert_proof_axioms join
end Forward
#assert_proof_axioms divergent
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin
