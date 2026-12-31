import DProject
import EBUse

/-! B's concrete Joint construction on exactly the plans returned by B.
Zero is just the initialization used for the inhabited model and for a
discriminating observer control. All byte data are selected by u. -/
namespace Q1.Progress.Output.Dispatch.Entrance
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u)

noncomputable def run : Original.Programs b :=
  fun d => (b d).model (fun _ _ _ => 0) (fun _ _ _ => 0)

theorem calls : Original.Calls b (run b) := fun _ _ => rfl

theorem standard : Original.Standard b (run b) := by
  intro d c r e other
  cases e <;> first | rfl | exact False.elim (other rfl)

theorem zero (d c : D) (k : Nat) : (((run b d).run c).v 7).initial (.output k (.x 7)) = 0 :=
  congrFun (((b d).anchoredModel (fun _ _ _ => 0) (fun _ _ _ => 0) c).2 7) _

#assert_proof_axioms run
#assert_proof_axioms calls
#assert_proof_axioms standard
#assert_proof_axioms zero
#print axioms standard
#print axioms run
end Q1.Progress.Output.Dispatch.Entrance
