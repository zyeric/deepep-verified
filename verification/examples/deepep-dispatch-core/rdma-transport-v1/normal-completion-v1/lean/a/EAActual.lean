import EARead
import BExecute

namespace Q1.Progress.Evening
open Native.Joint

/-- The alternating trace used by the original evaluator. -/
theorem actualCurrent (l : Launch) (n : Nat) : Current (Execute.actual l) n := by
  intro c i _
  change ((Execute.actual l).state i c).values _ (((Execute.actual l).offer i).atChannel c) = _
  unfold Choice.atChannel
  split <;> exact World.latestValues _ _ _

theorem actualBacked (l : Launch) (n : Nat) : Backed (Execute.actual l) n :=
  (actualCurrent l n).backed

theorem clientCurrent (l : Launch) (n : Nat) : Current (Pair.client l) n := by
  intro c i _
  change ((Pair.client l).state i c).values _ ((Pair.choose l i).atChannel c) = _
  unfold Choice.atChannel
  split <;> exact World.latestValues _ _ _

#assert_proof_axioms actualCurrent
#assert_proof_axioms actualBacked
#assert_proof_axioms clientCurrent
end Q1.Progress.Evening
