import BLast

namespace Q1.Progress.Native.Joint.Potential
variable {B : Launch} {v : Pair.Trace B} {n i : Nat}

structure Extent (v : Pair.Trace B) (n : Nat) : Prop where
  last : Last v n
  quiet : Quiet v n
  list : ∀ j, j ∈ changes v 0 n ↔ Advance v (v.offer j).channel j
  size : weight B (v.state 0) + (changes v 0 n).length ≤ budget B
  exactEnd : ∀ j, End v j ↔ v.Fair ∧ max 1 n ≤ j
  history : ∀ j, max 1 n ≤ j → v.Fair → CompleteHistory v j

theorem extent (cold : v.state 0 = Pair.initial B) : ∃ n, Extent v n := by
  obtain ⟨n,last,quiet⟩ := plateau v
  have history (j) (le : max 1 n ≤ j) (fair : v.Fair) : CompleteHistory v j := by
    apply completeAt cold (by omega)
    intro c
    obtain ⟨k,done⟩ := (fair c).terminates
    have yes : Complete (B.slice c) ((v.channel c).cut (max n k)) := done (max n k) (Nat.le_max_right _ _)
    rw [quiet _ (Nat.le_max_left _ _) c] at yes
    rwa [quiet _ (by omega) c]
  refine ⟨n,last,quiet,?_,bounded v 0 n,?_,history⟩
  · intro j
    rw [each cold,Nat.zero_add]
    exact ⟨fun e => e.2.2,fun e =>
      ⟨Nat.zero_le _,Nat.lt_of_not_ge fun le => quiet.forbids le e.effective,e⟩⟩
  · intro j
    constructor
    · intro done
      have later : Quiet v j := by
        intro u ge c
        change (v.state u c).cut _ = _
        rw [done.done.stays u ge]
        rfl
      exact ⟨fun c => fairAfter (done.done.complete c),
        Nat.max_le.mpr ⟨done.done.nonempty,last.le later⟩⟩
    · rintro ⟨fair,le⟩
      exact (history _ le fair).toEnd

theorem Extent.unique (x : Extent v n) (y : Extent v i) : n = i :=
  Nat.le_antisymm (x.last.le y.quiet) (y.last.le x.quiet)

theorem Extent.missing (x : Extent v n) :
    ¬ v.Fair ↔ ∃ c, ∀ j, ¬ Complete (B.slice c) ((v.channel c).cut j) := by
  constructor
  · intro unfair
    apply Classical.byContradiction
    intro none
    apply unfair
    intro c
    apply (fairIff _).mpr
    apply Classical.byContradiction
    exact fun h => none ⟨c,fun j done => h ⟨j,done⟩⟩
  · rintro ⟨c,never⟩ fair
    exact never _ ((x.history _ (Nat.le_refl _) fair).done.complete c)

#assert_proof_axioms extent
#assert_proof_axioms Extent.unique
#assert_proof_axioms Extent.missing
end Q1.Progress.Native.Joint.Potential
