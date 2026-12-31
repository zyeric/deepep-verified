import EAMonitorFull

/-! The first-failure timestamp is also the greatest accepted cut.
This holds for all three checks with no assumption on the suffix. -/
namespace Q1.Progress.Evening.Monitor.AllWords
open CreditBridge CreditBridge.Lift Viability

theorem Alarm.longest {P : Nat → Prop} {n : Nat} {old : Option Nat}
    (h : Alarm P n old) (k : Nat) : k ≤ old.getD n ↔ k ≤ n ∧ Through P k := by
  cases old with
  | none =>
    change Through P n at h
    exact ⟨fun le => ⟨le,fun i lt => h i (Nat.lt_of_lt_of_le lt le)⟩,fun ok => ok.1⟩
  | some j =>
    change j < n ∧ Through P j ∧ ¬P j at h
    change k ≤ j ↔ _
    exact ⟨fun le => ⟨Nat.le_trans le (Nat.le_of_lt h.1),
      fun i lt => h.2.1 i (Nat.lt_of_lt_of_le lt le)⟩,
      fun ok => Nat.le_of_not_gt fun lt => h.2.2 (ok.2 j lt)⟩

variable {l : Launch} {v : Pair.Trace l}

theorem words_length (cold : v.state 0 = Pair.initial l) (n k : Nat) :
    k ≤ (atTime v n).noOrigin.getD n ↔ k ≤ n ∧ Backed v k := by
  rw [(correct cold n).words.longest]
  exact ⟨fun h => ⟨h.1,fun c i hi => h.2 i hi c⟩,fun h => ⟨h.1,fun i hi c => h.2 c i hi⟩⟩

theorem guard_length (cold : v.state 0 = Pair.initial l) (n k : Nat) :
    k ≤ (atTime v n).rejected.getD n ↔ k ≤ n ∧ Reach v k :=
  (correct cold n).guard.longest k

theorem strict_length (cold : v.state 0 = Pair.initial l) (n k : Nat) :
    k ≤ (atTime v n).strict.getD n ↔ k ≤ n ∧ Full v k :=
  (correct cold n).every.longest k

theorem earliest (cold : v.state 0 = Pair.initial l) (n : Nat) :
    (atTime v n).strict.getD n =
      min ((atTime v n).rejected.getD n) ((atTime v n).noOrigin.getD n) := by
  have eq (k) : k ≤ (atTime v n).strict.getD n ↔
      k ≤ min ((atTime v n).rejected.getD n) ((atTime v n).noOrigin.getD n) := by
    rw [strict_length cold,Nat.le_min,guard_length cold,words_length cold,full_iff cold]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
  exact Nat.le_antisymm ((eq _).mp (Nat.le_refl _)) ((eq _).mpr (Nat.le_refl _))

#assert_proof_axioms Alarm.longest
#assert_proof_axioms words_length
#assert_proof_axioms guard_length
#assert_proof_axioms strict_length
#assert_proof_axioms earliest
end Q1.Progress.Evening.Monitor.AllWords
