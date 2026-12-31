import DSource
import ECReference

/-! Obtain a cell provider only for the explicit model theorem.
Its trace, cut and two byte inputs are parameters. -/
namespace Q1.Progress.Output.Dispatch.Entrance
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3300000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} (u : DLayout.SharedInput B)

theorem realize (cold : v.state 0 = Pair.initial B) (n : Nat) :
    Nonempty (Source v n u) := by
  obtain ⟨E,A,P,X,m,w,h⟩ := EveningC.Reference.realize cold n (fun d => u.bytes d)
  exact ⟨⟨⟨E,A,P,X,(h 0).binding.ok⟩,m,w,h⟩⟩

#assert_proof_axioms realize
#print axioms realize
end Q1.Progress.Output.Dispatch.Entrance
