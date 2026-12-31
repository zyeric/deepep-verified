import BExtent
import BTwoMarkers

/-! This consumer requires the canonical initial world. No fairness is
needed for prefix safety, exact accounting or existence of a good branch.
The conditional final field uses the original unmodified trace. -/
namespace Q1.Progress.Native.Joint
open Potential (weight budget changes Costed Extent)
variable {B : Launch}

theorem wholeRun (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) :
    (∀ t, AtTime v t ∧ PrefixResult B (tape v.offer t) (v.state t) ∧
      Realizes v (tape v.offer t) ∧
      ∃ w n, Costed B (tape v.offer t) (v.state t) w n) ∧
    (∀ t n, weight B (v.state t) + (changes v t n).length ≤ budget B) ∧
    (∃ n, Extent v n) ∧
    (v.Fair → Contract v ∧ Eventually (CompleteHistory v) ∧
      ∀ t, ∃ n, Costed B (tape v.offer t) (v.state t) v n) := by
  refine ⟨?_,Potential.bounded v,Potential.extent cold,?_⟩
  · intro t
    have h := Potential.finite (allChannels v cold t)
    exact ⟨safeAt v cold t,h.1,(atPrefix _ cold t).2,h.2.1⟩
  · intro fair
    obtain ⟨contract,ends⟩ := (combined v cold).2.2 fair
    exact ⟨contract,ends,fun t => (Potential.finite (allChannels v cold t)).2.2 v
      (atPrefix _ cold t).2 fair⟩

theorem measuredLast {label : String} {fuel n : Nat}
    (ok : (Execute.run label B fuel).complete = true)
    (support : Extent (Execute.actual B) n) :
    max 1 n = (Execute.run label B fuel).horizon := by
  have same (j) := (support.exactEnd j).symm.trans (Execute.firstEnd ok j)
  exact Nat.le_antisymm ((same _).mpr (Nat.le_refl _)).2
    ((same _).mp ⟨Execute.fair B,Nat.le_refl _⟩)

#assert_proof_axioms wholeRun
#assert_proof_axioms measuredLast
end Q1.Progress.Native.Joint
