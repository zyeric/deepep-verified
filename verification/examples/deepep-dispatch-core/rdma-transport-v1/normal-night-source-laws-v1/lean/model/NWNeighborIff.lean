import NWNeighborOrder

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution)
open Pulse (Node clock source)

set_option maxRecDepth 16384
set_option maxHeartbeats 5200000
variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat} {n : Nat}

abbrev LocalEdges (v : Pair.Trace B) (X : Execution Node Nat) :=
  Neighbors v (fun _ => True) (visible v X).cause

abbrev LocalEdgesAt (v : Pair.Trace B) (n : Nat) (X : Execution Node Nat) :=
  Neighbors v (fun i => i ≤ n) (part v X n).cause

theorem boundsIffLocal : Bounds v X ↔ LocalEdges v X := by
  constructor
  · intro h
    exact neighborsOfBounds h.trans h.strict (fun _ need => h.required need) h.allowed
  intro h
  have down : ∀ {i j : Nat}, i < j → True → True := fun _ _ => trivial
  exact ⟨h.trans,h.strict,fun need => h.lower down (fun _ => trivial) trivial need,
    fun wa loc edge => h.upper down (fun _ => trivial) (fun e => ⟨trivial,e.2.1⟩) wa loc edge⟩

theorem cutBoundsIffLocal : BoundsAt v n X ↔ LocalEdgesAt v n X := by
  constructor
  · intro h
    exact neighborsOfBounds h.trans h.strict h.required h.allowed
  intro h
  have down : ∀ {i j : Nat}, i < j → j ≤ n → i ≤ n :=
    fun lt le => Nat.le_of_lt (Nat.lt_of_lt_of_le lt le)
  exact ⟨h.trans,h.strict,fun le need => h.lower down (fun e => e.1.1) le need,
    fun wa loc edge => h.upper down (fun e => e.1.1) (fun e => ⟨e.2.1.1,liveActive e.2.1⟩) wa loc edge⟩

theorem streamIffNeighbors : Stream v X ↔ Matches v X ∧ LocalEdges v X :=
  streamIffBounds.trans (and_congr_right fun _ => boundsIffLocal)

theorem tapeIffNeighbors : Tape v n (part v X n) ↔ MatchesAt v n X ∧ LocalEdgesAt v n X :=
  tapeIffCutBounds.trans (and_congr_right fun _ => cutBoundsIffLocal)

theorem earlierLocal {m : Nat} (le : m ≤ n) (data : MatchesAt v n X) (h : LocalEdgesAt v n X) :
    MatchesAt v m X ∧ LocalEdgesAt v m X := by
  obtain ⟨d,b⟩ := cutBoundsPrefix le data (cutBoundsIffLocal.mpr h)
  exact ⟨d,cutBoundsIffLocal.mp b⟩

#assert_proof_axioms boundsIffLocal
#assert_proof_axioms cutBoundsIffLocal
#assert_proof_axioms streamIffNeighbors
#assert_proof_axioms tapeIffNeighbors
#assert_proof_axioms earlierLocal
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
