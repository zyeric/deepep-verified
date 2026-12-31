import VClasses

/-! Fresh impossibility forces a specific kind of real load, not just
a non-default candidate in the Attempt. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {a : Input} {u v : Run a} {d c : D} {n i j : Nat}

def OldFlag (v : Run a) (d : D) (i : Nat) :=
  ∃ r l, v.site i = .scan d ∧ (v.state i).asks a l (v.site i) = some (.retired d r) ∧
    ((v.state i).ports d r).retired = true ∧ v.values i (.retired d r) l = 0

theorem noFlag (init : v.state 0 = World.initial a) (ok : ReadAt v d i)
    (none : ¬ OldFlag v d i) (after : Prepared .fresh (v.state (i+1)) d) :
    Prepared .fresh (v.state i) d := by
  unfold Prepared at after ⊢
  by_cases site : v.site i = .scan d
  · rw [scanAt site,scanPorts site] at after
    apply scanPast (((v.sound i).scan d).columns 0).cursorBound (possible _ _ init _)
      _ (ok.exit site) after
    intro _ r ret l
    have nz : v.values i (.retired d r) l ≠ 0 := by
      intro zero
      by_cases ask : (v.state i).asks a l (v.site i) = some (.retired d r)
      · exact none ⟨r,l,site,ask,ret,zero⟩
      have val : v.values i (.retired d r) l = ((v.state i).ports d r).retired.toNat := by
        unfold Run.site at ask
        simp only [Run.values,World.values,ask,↓reduceIte]
        rfl
      rw [val,ret] at zero
      contradiction
    exact decide_eq_true nz
  · rw [scanStable site] at after
    rcases after with ok | win
    · exact .inl ok
    exact .inr (windowPast (Nat.le_refl _) (fun r => ((v.mono i).port d r).retired) win)

theorem forced (init : u.state 0 = World.initial a) (bad : ¬Viable .fresh u d n)
    (same : Same u v n) (le : n ≤ j) (done : Complete a (v.cut j)) (ok : Reads v d j) :
    ∃ i, n ≤ i ∧ i < j ∧ OldFlag v d i := by
  have cold := same.1.symm.trans init
  apply Classical.byContradiction
  intro absent
  have roll : ∀ t, n ≤ t → t ≤ j → Prepared .fresh (v.state t) d → Prepared .fresh (v.state n) d := by
    intro t lo
    induction lo with
    | refl => exact fun _ h => h
    | @step i hi ih =>
      intro lt atNext
      exact ih (by omega) (noFlag cold (ok i lt) (fun h => absent ⟨i,hi,lt,h⟩) atNext)
  apply bad
  apply (sameTest init same .fresh d).mpr
  exact ⟨fun i lt => ok i (by omega),roll _ le (Nat.le_refl _) (.inl (stopped cold d j (done.exited d)))⟩

#assert_proof_axioms forced
end Q1.Progress.Viability
