import ODMissPhase

/-! Native counter bounds computed from the launch alone. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

variable {a : Input} {B : Launch} {v : Pair.Trace B} {c : D} {w : Word} {l : L} {z k : Nat}

def wordCeiling (a : Input) : Word → Nat
  | .credit d s | .ready d s | .published d s | .report d _ s => a.total d s
  | .nvlHead d r | .nvlTail d r => a.rows d r
  | .retired _ _ => 1

theorem value_le_ceiling (u : Run a) (w : Word) (i : Nat) :
    w.value (u.cut i) ≤ wordCeiling a w := by
  cases w with
  | credit d s =>
    change ((u.cut i).link d s).applied ≤ a.total d s
    have chain := (u.valid i).chain d 0 s
    omega
  | ready d s => exact ((u.valid i).links d s).readyBound
  | published d s =>
    change ((u.cut i).link d s).published ≤ a.total d s
    have chain := (u.valid i).chain d 0 s
    omega
  | report d r s =>
    change ((u.cut i).port d r).report s ≤ a.total d s
    have chain := (u.valid i).chain d r s
    omega
  | nvlHead d r =>
    change ((u.cut i).port d r).head ≤ a.rows d r
    have bounds := ((u.valid i).owners d r).limit
    omega
  | nvlTail d r => exact ((u.valid i).owners d r).limit.2.2
  | retired d r =>
    change ((u.cut i).port d r).retired.toNat ≤ 1
    cases ((u.cut i).port d r).retired <;> decide

def launchCeiling (B : Launch) := max 1 (B.length 0 + B.length 1)

theorem ceiling_le_launch (B : Launch) (c : D) (w : Word) :
    wordCeiling (B.slice c) w ≤ launchCeiling B := by
  have totals (d : D) (s : S) : (B.slice c).total d s ≤ B.length s := by
    have localCount : (B.slice c).count s ≤ B.length s := by
      simp only [Launch.slice,Launch.split]
      split <;> omega
    refine Nat.le_trans ?_ localCount
    unfold Input.total Input.tokens
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  have one (d : D) (s : S) : (B.slice c).total d s ≤ launchCeiling B := by
    apply Nat.le_trans (totals d s)
    refine Nat.le_trans ?_ (Nat.le_max_right 1 (B.length 0 + B.length 1))
    rcases Q1.Progress.two s with rfl | rfl <;> omega
  have both (d : D) (r : R) : (B.slice c).rows d r ≤ launchCeiling B := by
    have rows (s : S) : (B.slice c).rowCount d r s ≤ B.length s := by
      refine Nat.le_trans ?_ (totals d s)
      unfold Input.rowCount Input.total
      exact List.length_filter_le _ _
    rw [Input.rows_eq]
    exact Nat.le_trans (Nat.add_le_add (rows 0) (rows 1)) (Nat.le_max_right _ _)
  cases w with
  | credit d s => exact one d s
  | ready d s => exact one d s
  | published d s => exact one d s
  | report d _ s => exact one d s
  | nvlHead d r => exact both d r
  | nvlTail d r => exact both d r
  | retired => exact Nat.le_max_left 1 (B.length 0 + B.length 1)

theorem PhaseLimit.budget (h : PhaseLimit v c w l z k) (n : Nat) :
    count (event (v.channel c) w l) n ≤
      z + k * (wordCeiling (B.slice c) w - w.value ((v.channel c).cut 0)) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ i =>
    apply Nat.le_trans (phase_count h i)
    exact Nat.add_le_add (Nat.le_refl z) (Nat.mul_le_mul_left k
      (Nat.sub_le_sub_right (value_le_ceiling (v.channel c) w i) _))

theorem boundedOfPhases (h : ∀ c w l, ∃ z k, PhaseLimit v c w l z k) : Bounded v := by
  intro c w l
  obtain ⟨_,_,limit⟩ := h c w l
  exact ⟨_,limit.budget⟩

#assert_proof_axioms wordCeiling
#assert_proof_axioms value_le_ceiling
#assert_proof_axioms launchCeiling
#assert_proof_axioms ceiling_le_launch
#assert_proof_axioms PhaseLimit.budget
#assert_proof_axioms boundedOfPhases
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
