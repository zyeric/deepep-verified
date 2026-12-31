import DeepEP.Specification
import ODLayoutTensorCall
import ProgressResult
import ODWorkerLoop

/-! 2. What is one execution?

Use the original transition system throughout. Each source has four
expert IDs and four weight words per token. The launch divides traffic
between two channels, each with RDMA and NVLink queues. -/
namespace DeepEP
set_option autoImplicit false
open Q1.Progress
open Q1.OccurrenceDelivery Q1.OccurrenceDelivery.LayoutSource
open Q1.OccurrenceDelivery.SourceCall

/-- Tensor.Arrays stores byte and word patterns. The lag is 0, 1 or 2. -/
abbrev Run (a : Tensor.Arrays) (experts : Nat) (lag : Fin 3) :=
  Pair.Trace (Tensor.app a experts lag)

variable {B : Launch} (v : Pair.Trace B)

/-- The transition equation is a field of every trace. It does not say
    that a worker will ever be selected. A schedule can include idle steps. -/
theorem transition (i : Nat) :
    Pair.tick B (v.offer i) (v.state i) = some (v.state (i+1)) :=
  v.step i

def FollowsSchedule (schedule : Retry.Crew.Dispatch) : Prop :=
  ∀ i, ((v.offer i).channel, (v.offer i).offer.site) =
    Retry.Crew.select B (v.state i) schedule i

/-- First completion on the given trace, with no wall-clock deadline. -/
def FirstFinish (m : Nat) : Prop :=
  v.Finished m ∧ ∀ j, v.Finished j → m ≤ j

/-- Two consequences of Finished. The data and grant queues are empty
    and no state changes at later cuts. The record also checks the
    replay, completion and accounting for both channels. -/
theorem afterFinish {m : Nat} (h : FirstFinish v m) :
    (∀ c d s, ((v.state m c).wire d s).data = [] ∧
      ((v.state m c).wire d s).grants = [] ∧
      (((v.state m c).tx s).lane d).held = none) ∧
    (∀ k, m ≤ k → v.state k = v.state m) :=
  ⟨h.1.drained, h.1.stays⟩

end DeepEP
