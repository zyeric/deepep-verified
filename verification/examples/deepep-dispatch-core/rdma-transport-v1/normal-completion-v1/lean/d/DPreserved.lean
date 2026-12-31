import DOrdered
import DReattach

/-! Extract the executions from the two devices already embedded in the
common graph. The equality uses the public plan, including its packing. -/
namespace Q1.Progress.Output.Dispatch.Ordered
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u) (run : Original.Programs b) (rings : Consumer.Rings b)
    (usual : Original.Standard b run) (clk : Original.Calls b run) (cut : Cut v n)
    (a : Graph)

theorem back (d : D) :
    (device b run rings usual clk cut a).run d = run d := by
  apply Reattach.ext
  intro c
  have first := ((device b run rings usual clk cut a).exactRun rings d c).1
  exact eq_of_heq (first.trans (joint b run rings usual clk cut a d c))

#assert_proof_axioms back
#print axioms back
end Q1.Progress.Output.Dispatch.Ordered
