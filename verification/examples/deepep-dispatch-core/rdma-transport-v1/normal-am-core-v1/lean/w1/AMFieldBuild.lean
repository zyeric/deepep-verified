import AMFieldRun

/-! Extra program order is allowed. For a fixed execution a generated
path can leave an early cut and come back, since the actual transitive
cause between its endpoints survives restriction. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def Builds (R : Event p → Event p → Prop) :=
  ∀ i j, steps u cold p i j → Chain R i j

theorem builds (keep : ∀ i j, steps u cold p i j → R i j) : Builds u cold p R :=
  fun i j e => .edge (keep i j e)

theorem self : Builds u cold p (steps u cold p) :=
  fun _ _ e => .edge e

theorem covers (g : Builds u cold p R) : Covers (program sch) (Chain R) := by
  intro i j edge
  have path := coverage u cold p i j edge
  clear edge
  induction path with
  | edge h => exact g _ _ h
  | join _ _ left right => exact .join left right

theorem fromBuilds (g : Builds u cold p R) (ok : Consistent (ordered (program sch) R) X) :
    LocalRun u cold R X ∧ Results u cold p R X :=
  projected u cold p ok (fun i j h => (covers u cold p g i j h).causal ok)
    (fun i j d => (g i j (.inr d)).causal ok)

#assert_proof_axioms builds
#assert_proof_axioms self
#assert_proof_axioms covers
#assert_proof_axioms fromBuilds
#print axioms fromBuilds
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
