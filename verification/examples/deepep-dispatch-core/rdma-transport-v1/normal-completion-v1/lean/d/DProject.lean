import EBEvening
import EBBytes
import DInPlace
import DFinish

/-! Consume A's full prefix and ask B for one projection per domain.
All later calls refer to these particular plans, clocks and payloads.
The observer application uses the same graph supplied by the caller. -/
namespace Q1.Progress.Output.Dispatch.Entrance
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}
  (u : DLayout.SharedInput B)
  (ready : Q1.Progress.Evening.Provider v n)
  (finish : v.Finished n)
  (fit : ∀ d, Output.Evening.Fits B d)

noncomputable def channels : Consumer.Both v n u :=
  fun d => Output.Evening.project ready.cold finish (Output.Evening.Payload.ofBytes (u.bytes d))
    (fit d) (compatible ready d)

theorem origin (d : D) : Output.Evening.Original (channels u ready finish fit d) :=
  Output.Evening.original ready.cold finish (Output.Evening.Payload.ofBytes (u.bytes d))
    (fit d) (compatible ready d)

theorem rings : Consumer.Rings (channels u ready finish fit) := by
  intro d c
  have geometry := (origin u ready finish fit d c).2.2.2
  exact ⟨geometry.1,geometry.2,fun _ => rfl⟩

#assert_proof_axioms channels
#assert_proof_axioms origin
#assert_proof_axioms rings
#print axioms channels
end Q1.Progress.Output.Dispatch.Entrance
