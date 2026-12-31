import W2PODevice
import DReattach

/-! Consume a pre-existing device and an arbitrary selected cause
extension. Only the six field dependency families enter program order,
even when some extra *cause* facts are retained for other clients. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Device
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask (Family exactRestriction)
set_option maxRecDepth 32768
set_option maxHeartbeats 900000

section Program
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g a : Graph} (b : Boundary g) (r : Trim (b.order a))

theorem sameProgram (z : DeviceView v n u g) (m : ∀ d, Direct.Map v d n a.E a.A) :
    proposed (z.move (embed b r)) (Collate.maps g a m) =
    proposed (b.inserted a z) (Collate.maps g a m) := by
  have same := funext (output b r z)
  unfold proposed
  rw [same]
  <;> rfl

theorem family (s : Schedule r.graph) (mark : r.graph.E → Nat → Prop)
    (seen : Nat → r.graph.E → Prop) :
    Family s.program r.x mark seen ↔
      Family (Collate.graph g a).p (Collate.graph g a).x mark seen ∧
      (∀ k i j, r.edge i j → seen k j → seen k i) := by
  refine Iff.trans ?_ (r.family_old_program mark seen)
  constructor
  · intro h
    exact ⟨h.exactAt,h.grows,h.past,fun k =>
      (exactRestriction r.valid).mpr ((exactRestriction s.consistent).mp (h.check k))⟩
  · intro h
    exact ⟨h.exactAt,h.grows,h.past,fun k =>
      (exactRestriction s.consistent).mpr ((exactRestriction r.valid).mp (h.check k))⟩
end Program
#assert_proof_axioms sameProgram
#assert_proof_axioms family
#print axioms family
end Q1.Progress.Output.Dispatch.W2PO.Device
