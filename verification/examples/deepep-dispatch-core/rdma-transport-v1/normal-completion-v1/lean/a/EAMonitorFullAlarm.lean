import EARead

/-! A sticky first-failure register. All timestamps here index attempts,
so a failure at j is first observable after consuming j+1 choices. -/
namespace Q1.Progress.Evening.Monitor.AllWords

def mark (old : Option Nat) (i : Nat) (ok : Bool) : Option Nat :=
  match old with
  | some j => some j
  | none => if ok then none else some i

def Through (P : Nat → Prop) (n : Nat) := ∀ i, i < n → P i

def Alarm (P : Nat → Prop) (n : Nat) : Option Nat → Prop
  | none => Through P n
  | some j => j < n ∧ Through P j ∧ ¬P j

namespace Alarm
variable {P : Nat → Prop} {n : Nat} {old : Option Nat} {ok : Bool}

theorem zero (P : Nat → Prop) : Alarm P 0 none :=
  fun i lt => False.elim (Nat.not_lt_zero i lt)

theorem add (prior : Alarm P n old) (now : ok = true ↔ P n) :
    Alarm P (n+1) (mark old n ok) := by
  cases old with
  | some j =>
    change j < n ∧ Through P j ∧ ¬P j at prior
    exact ⟨Nat.lt_succ_of_lt prior.1,prior.2⟩
  | none =>
    change Through P n at prior
    cases ok with
    | false => exact ⟨Nat.lt_succ_self n,prior,fun h => Bool.false_ne_true (now.mpr h)⟩
    | true =>
      change Through P (n+1)
      intro i lt
      by_cases eq : i = n
      · subst i
        exact now.mp rfl
      exact prior i (by omega)

theorem cleared (h : Alarm P n old) : old = none ↔ Through P n := by
  cases old with
  | none => exact ⟨fun _ => h,fun _ => rfl⟩
  | some j =>
    change j < n ∧ Through P j ∧ ¬P j at h
    constructor
    · intro eq
      contradiction
    exact fun ok => False.elim (h.2.2 (ok j h.1))

theorem first (h : Alarm P n old) (j : Nat) :
    old = some j ↔ j < n ∧ Through P j ∧ ¬P j := by
  constructor
  · rintro rfl
    exact h
  rintro ⟨lt,prior,bad⟩
  cases old with
  | none =>
    change Through P n at h
    exact False.elim (bad (h j lt))
  | some k =>
    change k < n ∧ Through P k ∧ ¬P k at h
    have lo : ¬ k < j := fun before => h.2.2 (prior k before)
    have hi : ¬ j < k := fun before => bad (h.2.1 j before)
    exact congrArg some (Nat.le_antisymm (Nat.le_of_not_gt hi) (Nat.le_of_not_gt lo))

#assert_proof_axioms zero
#assert_proof_axioms add
#assert_proof_axioms cleared
#assert_proof_axioms first
end Alarm
end Q1.Progress.Evening.Monitor.AllWords
