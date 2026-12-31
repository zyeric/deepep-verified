import BWeak

/-! A controlled isolation experiment. Select a single channel, leaving
the other channel idle. Global fairness is not asserted for that run. -/
namespace Q1.Progress.Native
variable {b : Launch} {c : D} {u : Run (b.slice c)}

def focus (b : Launch) (c : D) (u : Run (b.slice c)) : Pair.Trace b :=
  let f := fun j => Choice.mk c (u.offer j)
  { state := fun i e => drive (b.slice e) (Pair.initial b e) (fun j => (f j).atChannel e) i
    offer := f
    origin := .initial
    step := fun _ => rfl }

theorem selected (u : Run (b.slice c)) (cold : u.state 0 = World.initial (b.slice c)) :
    (focus b c u).channel c = u := by
  let w := (focus b c u).channel c
  have offer : w.offer = u.offer := by
    funext j
    change (Choice.mk c (u.offer j)).atChannel c = _
    simp [Choice.atChannel]
  have same : w.state = u.state := by
    funext j
    induction j with
    | zero => exact cold.symm
    | succ j eq =>
      have e := w.step j
      rw [offer,eq] at e
      exact Option.some.inj (e.symm.trans (u.step j))
  change w = u
  suffices ext : ∀ v w : Run (b.slice c), v.state = w.state → v.offer = w.offer → v = w from
    ext _ _ same offer
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ rfl rfl
  rfl

theorem unselected (u : Run (b.slice c)) (e : D) (other : e ≠ c) (n : Nat) :
    (focus b c u).state n e = World.initial (b.slice e) := by
  induction n with
  | zero => rfl
  | succ j ih =>
    exact (Pair.isolated ((focus b c u).step j) e (Ne.symm other)).trans ih

/-- Safe at every prefix and extendible at every prefix. Neither fact
makes the infinite run complete. The selected channel has bounded JointRetry. -/
structure Stalled (b : Launch) (c : D) (u : Run (b.slice c)) : Prop where
  localGuarantees : Extra.Shared u
  exact : (focus b c u).channel c = u
  safe : ∀ n, At Checked (focus b c u) n
  selectedSafe : ∀ n, Local b c u n
  never : ∀ n, ¬ Complete (b.slice c) (((focus b c u).channel c).cut n)
  noFinish : ∀ n, ¬ (focus b c u).Finished n
  notFair : ¬ Extra.Window.Fair u
  resumable : ∀ n, ∃ v, Extension Checked b (tape (focus b c u).offer n) ((focus b c u).state n) v ∧
    (∀ j, j ≤ n → tape v.offer j = tape (focus b c u).offer j ∧ v.state j = (focus b c u).state j) ∧
    (∀ j, j ≤ n → (v.channel c).cut j = u.cut j)

theorem stalled (bad : Extra.Shared u) : Stalled b c u := by
  let w := focus b c u
  have eq : w.channel c = u := selected u bad.init
  have off (j) : ¬ Complete (b.slice c) ((w.channel c).cut j) := by
    rw [eq]; exact bad.stuck j
  refine ⟨bad,eq,checkedAt w rfl,localAt u bad.init,off,fun n fin => off n (fin.complete c),?_,?_⟩
  · intro fair
    obtain ⟨j,done⟩ := fair.completes
    exact bad.stuck j (done j (Nat.le_refl _))
  · intro n
    obtain ⟨v,ext,same⟩ := resume w rfl n
    refine ⟨v,ext,same,fun j le => ?_⟩
    rw [← eq]
    exact congrArg (fun x : Pair.State => (x c).cut (b.slice c)) (same j le).2

theorem reportStall (large : 4 < (b.slice c).total 0 0) :
    let u := Extra.Reports.trace (b.slice c)
    Stalled b c u ∧ (∀ d r, Extra.VoteAt u d r) ∧
      ∀ d r s, Extra.Window.ColumnMiss u d r s ↔ d = 0 ∧ r = 1 ∧ s = 0 := by
  obtain ⟨bad,flags,miss⟩ := Extra.Window.counterIssue large
  exact ⟨stalled bad,flags,miss⟩

theorem flagStall (b : Launch) (c : D) :
    let u := Extra.Rows.trace (b.slice c)
    Stalled b c u ∧ (∀ d r s, Extra.Window.Column u d r s) ∧
      ∀ d r, Extra.Window.FlagMiss u d r ↔ d = 0 ∧ r = 1 := by
  obtain ⟨bad,reports,miss⟩ := Extra.Window.counterExit (b.slice c)
  exact ⟨stalled bad,reports,miss⟩

#assert_proof_axioms selected
#assert_proof_axioms unselected
#assert_proof_axioms stalled
#assert_proof_axioms reportStall
#assert_proof_axioms flagStall
end Q1.Progress.Native
