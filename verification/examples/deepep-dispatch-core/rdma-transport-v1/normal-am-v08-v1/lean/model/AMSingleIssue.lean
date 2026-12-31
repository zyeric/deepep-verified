import AMCellIncomparable

/-! One copy issue consumes the chosen channel and owner site.
The issue start tick is therefore injective even across owners. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open _root_.W2.Stream (Issue Ended Posting)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

variable {B : Launch} {v : Pair.Trace B}

theorem visitsOfOne (single : Subsingleton (Issue v)) {d d' : D} {n : Nat}
    (a : Visit v d n) (b : Visit v d' n) : a.clock = b.clock := by
  exact congrArg Ended.time (a.endAt.key b.endAt (single.elim _ _))

#assert_proof_axioms visitsOfOne
#print axioms visitsOfOne
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
