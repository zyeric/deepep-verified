import EAProvider
import BBacking
import BVote

/-! Native.Backed is a credit-only consumer. It requires neither
the all-word adapter nor visibility of future reads. -/
namespace Q1.Progress.Evening
open CreditBridge CreditBridge.Lift
variable {l : Launch} {v : Pair.Trace l} {n i : Nat}

theorem credit (h : Reach v n) (c : D) : Native.Backed (v.channel c) n := by
  intro j lt d s t ask
  exact (h j lt c d).1.credit s (Input.warp t) (Native.Joint.sameRequest.mpr ⟨t,rfl,ask⟩)

theorem fullCredit (h : Backed v n) (c : D) : Native.Backed (v.channel c) n := by
  intro j lt d s t ask
  exact (of_history ((backed_iff _ _).mp h c j lt) d).credit s (Input.warp t)
    (Native.Joint.sameRequest.mpr ⟨t,rfl,ask⟩)

theorem activeReport (h : Reach v n) (c d : D) (s : S) (r : R) (lt : i < n)
    (ask : AtRead (v.channel c) i (.report d r s)
      (N9.CoordinatorWindow.Projected.activeLane s)) :
    ∃ j, Birth (v.channel c) i (.report d r s)
      (N9.CoordinatorWindow.Projected.activeLane s) j := by
  apply Origin.birth
  have scan := (h i lt c d).1.scan s r ask
  have eq : raw (v.channel c) d s r i = (v.channel c).values i (.report d r s)
      (N9.CoordinatorWindow.Projected.activeLane s) := Nat.min_eq_left (valueBound _ _ _ _)
  rw [eq] at scan
  exact scan

theorem activeCredit (h : Reach v n) (c d : D) (s : S) (w : W) (lt : i < n)
    (ask : Request (v.channel c) d s w i) :
    ∃ j, Birth (v.channel c) i (.credit d s)
      (N9.CoordinatorWindow.Projected.activeLane d) j :=
  Origin.birth ((h i lt c d).1.credit s w ask)

#assert_proof_axioms credit
#assert_proof_axioms fullCredit
#assert_proof_axioms activeReport
#assert_proof_axioms activeCredit
end Q1.Progress.Evening
