import DeepEP.Correctness
import ODJointRealize

/-! 5. Connect the independently written statement to the proof.
    There is no new protocol, trace generator or termination hypothesis. -/
namespace DeepEP
set_option autoImplicit false
open Q1.Progress
open Q1.OccurrenceDelivery Q1.OccurrenceDelivery.LayoutSource
open Q1.OccurrenceDelivery.SourceCall

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

/-- The full original theorem must type-check directly at Statement.
    No logical transformations or additional hypotheses are permitted here. -/
theorem checked : Statement :=
  @Choices.tensorAtLengthRawIff

/-- Use the right-to-left direction on the supplied trace. The first
    finish and the row observations come from the very same result. -/
theorem normalDispatch {a : Tensor.Arrays} {E : Nat} (h : Tensor.Guards E)
    (ok : ValidInput a E) (lag : Fin 3) (pad : Tensor.Padding)
    (room : a.length 0 + a.length 1 ≤ 44739242)
    {v : Run a E lag} {X : PollGraph} {schedule : Schedule}
    (cold : v.state 0 = Pair.initial (Tensor.app a E lag))
    (steps : FollowsSchedule v schedule) (conditions : Conditions v X schedule) :
    let u := Tensor.supply h ok lag pad
    Model.batch u = Tensor.batch a ∧
      ∃ fit : ∀ d, Q1.Progress.Output.Evening.Fits (Tensor.app a E lag) d,
        FinishesAndDelivers u fit v X := by
  have root := @checked schedule a E h ok lag pad room v X cold steps
  obtain ⟨same, _, _, fit, result, _⟩ := root.mpr conditions
  exact ⟨same, fit, readResult _ fit v X result⟩

-- Reject undeclared trust, including sorryAx, transitively.
#assert_proof_axioms delivery_iff
#assert_proof_axioms transition
#assert_proof_axioms afterFinish
#assert_proof_axioms expertBounds
#assert_proof_axioms readResult
#assert_proof_axioms checked
#assert_proof_axioms normalDispatch
#print axioms checked
#print axioms normalDispatch

end DeepEP
