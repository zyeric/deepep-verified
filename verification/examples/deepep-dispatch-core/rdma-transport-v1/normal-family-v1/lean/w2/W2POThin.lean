import W2POHull
import W2POEdges
import W2Family

/-! The selected edges are exactly D's field operands. A family on
the new graph with a particular calendar is equivalent to a family on
the old graph with that calendar plus one local test per operand. -/
namespace Q1.Progress.Output.Dispatch.W2PO
open CommVerify.DeepEP.Normal CommVerify.EventGraph
open _root_.W2.Mask (Backed Past program execution Family exactRestriction)
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

namespace Trim
variable {g : Graph} {p : Order g} (r : Trim p)
    (mark : g.E → Nat → Prop) (seen : Nat → g.E → Prop)

theorem family_iff :
    Family r.stamp.program r.x mark seen ↔
    Family g.p g.x mark seen ∧
    (∀ n i j, r.edge i j → seen n j → seen n i) := by
  constructor
  · intro h
    have per := fun n => (r.exactPrefix (seen n)).mp ⟨h.check n,h.past n⟩
    exact ⟨⟨h.exactAt,h.grows,fun n => (per n).2.1,
      fun n => (exactRestriction g.ok).mpr (per n).1⟩,fun n => (per n).2.2⟩
  · rintro ⟨h,added⟩
    have per := fun n => (r.exactPrefix (seen n)).mpr
      ⟨(exactRestriction g.ok).mp (h.check n),h.past n,added n⟩
    exact ⟨h.exactAt,h.grows,fun n => (per n).2,fun n => (per n).1⟩

theorem family_old_program :
    Family g.p r.x mark seen ↔
    Family g.p g.x mark seen ∧
    (∀ n i j, r.edge i j → seen n j → seen n i) := by
  constructor
  · intro h
    have per := fun n => (r.unchangedProgram (seen n)).mp ⟨h.check n,h.past n⟩
    exact ⟨⟨h.exactAt,h.grows,fun n => (per n).2.1,
      fun n => (exactRestriction g.ok).mpr (per n).1⟩,fun n => (per n).2.2⟩
  · rintro ⟨h,added⟩
    have per := fun n => (r.unchangedProgram (seen n)).mpr
      ⟨(exactRestriction g.ok).mp (h.check n),h.past n,added n⟩
    exact ⟨h.exactAt,h.grows,fun n => (per n).2,fun n => (per n).1⟩

#assert_proof_axioms family_iff
#assert_proof_axioms family_old_program
#print axioms family_iff
end Trim

namespace Thin
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} (p : Order g) {z : DeviceView v n u p.graph}
    {m : ∀ d, Direct.Map v d n g.E g.A}
    (pre : Overlay.Before z m)

def bridge : Trim p where
  edge := (Overlay.schedule pre).extra
  bounded h := (Overlay.schedule pre).justified h

theorem schedule : (bridge p pre).stamp.program = proposed z m := rfl

theorem edge_iff (R : g.E → g.E → Prop) :
    (∀ i j, (bridge p pre).edge i j → R i j) ↔ Need z m R := by
  constructor
  · intro h d x t f used
    exact h _ _ ⟨d,x,t,f,used,rfl,rfl⟩
  · rintro need _ _ ⟨d,x,t,f,used,rfl,rfl⟩
    exact need d x t f used

theorem oneCut (s : g.E → Prop) :
    (Consistent (program (proposed z m) s) (execution (bridge p pre).x s) ∧
        Past (bridge p pre).x s) ↔
    Backed g.p g.x s ∧ Past g.x s ∧ Need z m (fun i j => s j → s i) :=
  ((bridge p pre).exactPrefix s).trans
    (and_congr Iff.rfl (and_congr Iff.rfl (edge_iff p pre _)))

theorem family (mark : g.E → Nat → Prop) (seen : Nat → g.E → Prop) :
    Family (proposed z m) (bridge p pre).x mark seen ↔
    Family g.p g.x mark seen ∧
    (∀ k, Need z m (fun i j => seen k j → seen k i)) := by
  refine ((bridge p pre).family_iff mark seen).trans (and_congr Iff.rfl ?_)
  exact ⟨fun h k => (edge_iff p pre _).mp (h k),
    fun h k => (edge_iff p pre _).mpr (h k)⟩

theorem timed (t : g.E → Nat) :
    (∀ k, let s := fun i => t i ≤ k
          Consistent (program (proposed z m) s) (execution (bridge p pre).x s) ∧
          Past (bridge p pre).x s) ↔
    (∀ i, g.p.access i = .read → t (g.x.readsFrom i) ≤ t i) ∧
    (∀ i j, g.x.cause i j → t i ≤ t j) ∧
    Need z m (fun i j => t i ≤ t j) :=
  ((bridge p pre).timed t).trans
    (and_congr Iff.rfl (and_congr Iff.rfl (edge_iff p pre _)))

#assert_proof_axioms bridge
#assert_proof_axioms schedule
#assert_proof_axioms edge_iff
#assert_proof_axioms oneCut
#assert_proof_axioms family
#assert_proof_axioms timed
#print axioms oneCut
#print axioms family
#print axioms timed
end Thin
end Q1.Progress.Output.Dispatch.W2PO
