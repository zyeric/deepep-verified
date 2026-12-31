import ODSpec
import DLayoutInput

/-! Only source offsets and rank intervals. No mask, receive ledger or
    output samples occur in the input batch. -/
namespace Q1.OccurrenceDelivery.Model
open Q1.Progress (Launch)
variable {B : Launch}

def batch (u : Q1.Progress.Output.DLayout.SharedInput B) : Batch where
  length := B.length
  idx p k := u.data p.1 p.2 (1544+k.val)
  weightBits p k := u.data p.1 p.2 (1548+k.val)

def layout (u : Q1.Progress.Output.DLayout.SharedInput B) : Layout where
  lo z := u.lo z.1 z.2
  width z := u.experts z.1 z.2

theorem legal (u : Q1.Progress.Output.DLayout.SharedInput B) : Legal (batch u) :=
  fun p lt k => u.top p.1 p.2 lt k.val k.isLt

#assert_proof_axioms legal
end Q1.OccurrenceDelivery.Model
