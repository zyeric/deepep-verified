import VBoundary
import VSingle

/-! Sharp cut indices on A's exact schedule. The attempted bad close is
step 24 (zero based), distinct from the two earlier loss boundaries. -/
namespace Q1.Progress.Viability.Split
open CreditBridge CreditBridge.Lift CreditBridge.Lift.SplitVote

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cuts :
    (∀ i : Fin 9, Prepared .fresh (run.state i.val) 0) ∧
    ¬ Prepared .fresh (run.state 9) 0 ∧
    Prepared .history (run.state 22) 0 ∧ ¬ Prepared .history (run.state 23) 0 ∧
    phase (board run 0 9) = 1 ∧ phase (board run 0 22) = 14 ∧
    phase (board run 0 23) = 15 ∧ phase (board run 0 24) = 16 ∧
    repair .history (run.state 22) 0 = [probe .history 0] := by
  constructor
  · decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rfl

theorem later : FreshAfter run 9 := by
  intro i hi
  have eq : run.offer i = fresh (.scan 0) := by
    change choose i = _
    simp [choose,show ¬ i < 8 from by omega,show i ≠ 8 from by omega,fresh]
  exact nowAt eq

theorem freshCuts (n : Nat) : Viable .fresh run 0 n ↔ n ≤ 8 := by
  constructor
  · intro ok
    apply Nat.le_of_not_gt
    intro late
    have earlier := freshClosed (u := run) rfl (show 9 ≤ n from by omega)
      (fun i lo _ => later i lo) ok
    exact cuts.2.1 earlier.2
  · intro h
    exact ⟨fun i lt => fits i (by omega),cuts.1 ⟨n,by omega⟩⟩

theorem oldCuts (n : Nat) : Viable .history run 0 n ↔ n ≤ 22 := by
  constructor
  · intro ok
    exact Nat.le_of_not_gt fun late => cuts.2.2.2.1 (historyClosed rfl late ok).2
  · intro early
    exact historyClosed rfl early ⟨fun i lt => fits i (by omega),cuts.2.2.1⟩

theorem sharp (c : D) (n : Nat) :
    (Exact run c 0 n ↔ n ≤ 24) ∧
    (CanFinish .fresh run c 0 n ↔ n ≤ 8) ∧
    (CanFinish .history run c 0 n ↔ n ≤ 22) :=
  ⟨impossible.sharp c n, (viable_iff rfl _ _ _ _).symm.trans (freshCuts n),
    (viable_iff rfl _ _ _ _).symm.trans (oldCuts n)⟩

theorem first : First .fresh run 0 9 ∧ First .history run 0 23 := by
  unfold First
  simp only [freshCuts,oldCuts]
  refine ⟨⟨by decide,fun n h => ?_⟩,⟨by decide,fun n h => ?_⟩⟩
  all_goals
    omega

theorem no24 : Exact run 0 0 24 ∧ ¬ FinishesOnce .history run 0 0 24 :=
  ⟨beforeClose 0,fun h => Nat.not_le.mpr (by decide : 22 < 24) ((oldCuts 24).mp (h.test rfl))⟩

#assert_proof_axioms sharp
#assert_proof_axioms first
#assert_proof_axioms no24
end Q1.Progress.Viability.Split
