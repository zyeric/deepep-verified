import EAForOutput
import EBBytes
import DLayoutInput
import DLayoutBounds

/-! A supplies B's three distinct read premises on exactly the same
Choice prefix. Inactive words use the original normalization rule.
No global latest-value restriction and no future extension are used. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d c : D}


theorem backing (h : Q1.Progress.Evening.Backed v n) (c : D) :
    Native.Backed (v.channel c) n := Q1.Progress.Evening.fullCredit h c

theorem fromQueues (h : Q1.Progress.Evening.Queues (v.channel c) d n) :
    Output.Evening.QueueReads (v.channel c) d n := by
  refine ⟨?_,fun r i hi => h.returned i hi r 0⟩
  intro r i hi
  obtain ⟨j,le,atJ⟩ := h.posted i hi r 0
  exact ⟨j,le,(((v.channel c).sound j).endp d r).equal.symm.trans atJ⟩

theorem queue (h : Q1.Progress.Evening.Backed v n) (c d : D) :
    Output.Evening.QueueReads (v.channel c) d n := fromQueues (h.queues c d)

theorem compatible (h : Q1.Progress.Evening.Provider v n) (d : D) :
    Output.Evening.Reads v n d :=
  ⟨(h.domain d).reads,(h.domain d).credit,fun c => fromQueues ((h.domain d).queues c)⟩

abbrev payload (a : Direct.Bytes B d) := Output.Evening.Payload.ofBytes a

theorem enough (short : B.length 0 + B.length 1 ≤ 44739242) (d : D) :
    Output.Evening.Fits B d :=
  fun r => DLayout.short B short d r

#assert_proof_axioms fromQueues
#assert_proof_axioms backing
#assert_proof_axioms queue
#assert_proof_axioms compatible
#assert_proof_axioms enough
#print axioms compatible
end Q1.Progress.Output.Dispatch
