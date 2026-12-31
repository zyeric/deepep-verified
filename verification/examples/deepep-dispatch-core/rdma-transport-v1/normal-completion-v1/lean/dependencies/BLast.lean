import BVolumes

/-! A finite, exact set of changes even for an arbitrary unfair run.
The final plateau is about the two cuts only. Other internal state
may still change. No last retry or upper bound on its clock is assumed. -/
namespace Q1.Progress.Native.Joint.Potential
variable {B : Launch} {v : Pair.Trace B} {n i : Nat}

def Quiet (v : Pair.Trace B) (n : Nat) :=
  ∀ i, n ≤ i → ∀ c, (v.channel c).cut i = (v.channel c).cut n

def Last (v : Pair.Trace B) (n : Nat) :=
  n = 0 ∨ ∃ i c, n = i+1 ∧ Effective v c i

theorem plateau (v : Pair.Trace B) : ∃ n, Last v n ∧ Quiet v n := by
  suffices rec : ∀ k t, budget B ≤ weight B (v.state t) + k → Last v t →
      ∃ n, Last v n ∧ Quiet v n from rec (budget B) 0 (by omega) (.inl rfl)
  intro k
  induction k with
  | zero =>
    intro t ge final
    refine ⟨t,final,fun i le c => ?_⟩
    have hi := atTime v i
    have h := monotone v le
    exact (h.equal (Nat.le_antisymm h.le (by omega)) c).symm
  | succ k ih =>
    intro t ge final
    by_cases step : ∃ i c, t ≤ i ∧ Effective v c i
    · obtain ⟨i,c,le,raise⟩ := step
      have rise := (strict v i).mpr ⟨c,raise⟩
      have lo := (monotone v le).le
      exact ih (i+1) (by omega) (.inr ⟨_,_,rfl,raise⟩)
    refine ⟨t,final,?_⟩
    intro i le
    induction le with
    | refl => exact fun _ => rfl
    | step ge earlier =>
      rename_i i
      have flat := monotone v (Nat.le_succ i)
      have eq : weight B (v.state i) = weight B (v.state (i+1)) := by
        apply Nat.le_antisymm flat.le
        apply Nat.le_of_not_gt
        intro lt
        obtain ⟨c,edge⟩ := (strict v i).mp lt
        exact step ⟨_,_,ge,edge⟩
      exact fun c => (flat.equal eq c).symm.trans (earlier c)

theorem Quiet.forbids (h : Quiet v n) (le : n ≤ i) {c} (edge : Effective v c i) : False :=
  edge.strict ((h (i+1) (Nat.le_succ_of_le le) c).trans (h i le c).symm)

theorem Last.le (h : Last v n) (quiet : Quiet v i) : n ≤ i := by
  rcases h with zero|⟨j,c,eq,step⟩
  · omega
  exact Nat.le_of_not_gt fun lt => quiet.forbids (i := j) (by omega) step

#assert_proof_axioms plateau
#assert_proof_axioms Quiet.forbids
#assert_proof_axioms Last.le
end Q1.Progress.Native.Joint.Potential
