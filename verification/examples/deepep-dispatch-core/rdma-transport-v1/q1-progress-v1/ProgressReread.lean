import ProgressVote
import ProgressWorkers

namespace Q1.Progress

namespace Run
variable {a : Input} (u : Run a)

/-- Even if a stale value is returned, the same lane really reads this
word again and obtains a current value within n further global attempts. -/
def Retry (n : Nat) : Prop :=
  ∀ i w l, (u.state i).asks a l (u.site i) = some w →
    ∃ j, i ≤ j ∧ j ≤ i + n ∧ (u.state j).asks a l (u.site j) = some w ∧
      u.values j w l = w.value (u.cut j)

end Run

namespace Cases.Vote
variable (a : Input)

theorem oldAt (i l) (old : ((run a).offer i).sample l ≠ none) :
    ∃ k, i = 18*k ∧ l = lane k := by
  change (offer a i).sample l ≠ none at old
  simp only [offer] at old
  split at old
  · exact (old rfl).elim
  · refine ⟨i/18,?_⟩
    simp only at old
    split at old
    · rename_i hit
      exact ⟨by omega,hit.2⟩
    · contradiction

theorem first (k l) :
    ((run a).state (18*k)).asks a l ((run a).site (18*k)) = some (.retired 0 0) := by
  have site : (run a).site (18*k) = .scan 0 := congrArg Attempt.site (inside a k 0 (by decide))
  rw [site]
  exact (start a k).asks _ _ _ rfl

theorem retry : (run a).Retry 18 := by
  intro i w l ask
  by_cases now : ((run a).offer i).sample l = none
  · exact ⟨i,Nat.le_refl _,Nat.le_add_right _ _,ask,World.latestLane _ _ _ _ _ now⟩
  obtain ⟨k,rfl,rfl⟩ := oldAt a _ _ now
  have word := Option.some.inj (ask.symm.trans (first a k _))
  subst w
  have fresh : ((run a).offer (18*(k+1))).sample (lane k) = none := by
    apply Classical.byContradiction
    intro old
    obtain ⟨j,eq,same⟩ := oldAt a _ _ old
    have index : j = k+1 := by omega
    rw [index] at same
    unfold lane at same
    split at same <;> split at same <;> first | omega | contradiction
  exact ⟨18*(k+1),by omega,by omega,first a _ _,World.latestLane _ _ _ _ _ fresh⟩

/-- This is a run of the same tick, starting from initialization. The
only omitted fairness conjunct is eventual visibility, and not even the
bounded retry guarantee prevents a stuck warp vote. -/
theorem obstructed :
    (run a).state 0 = World.initial a ∧ (run a).Workers ∧
      (run a).FairKind .transport ∧ (run a).FairKind .copy ∧
      (run a).Retry 18 ∧ ¬ (run a).Visible ∧ neverDone (run a) := by
  have bad : neverDone (run a) :=
    fun i h => Bool.false_ne_true ((alive a i).symm.trans (h.exited 0))
  refine ⟨rfl,Run.workers_iff.mpr (schedule a _),schedule a _,schedule a _,retry a,?_,bad⟩
  intro vis
  obtain ⟨n,h⟩ := (show (run a).Fair from
    ⟨schedule a _,vis,schedule a _,schedule a _⟩).terminates
  exact bad n (h n (Nat.le_refl _))

/-- The alternating false flag really is stale. The first reader
eventually retires, so both sources have delivered all their records to
this domain. The other lanes cannot remove the false vote. -/
theorem realMiss :
    Eventually (fun i => (((run a).cut i).port 0 0).retired = true) ∧
    Eventually (fun i => ∀ s, (((run a).cut i).link 0 s).published = a.total 0 s) ∧
    Fixed (run a).cut ∧ ¬ Fixed (run a).state := by
  let u := run a
  have occurs : ∃ n, ((u.cut n).port 0 0).retired = true := by
    apply Classical.byContradiction
    intro never
    apply (obstructed a).2.2.2.2.2.1
    intro w l _
    refine ⟨0,fun i _ ask => ?_⟩
    by_cases ok : (u.offer i).sample l = none
    · exact World.latestLane _ _ _ _ _ ok
    obtain ⟨k,rfl,rfl⟩ := oldAt a _ _ ok
    have word := Option.some.inj (ask.symm.trans (first a k _))
    subst w
    have off := Bool.eq_false_iff.mpr (fun live => never ⟨18*k,live⟩)
    change (u.state _).values a (u.offer _) _ _ = Word.value (u.cut _) _
    simp only [World.values,show (u.offer (18*k)).site = .scan 0 from
      congrArg Attempt.site (inside a k 0 (by decide))]
    change ((u.state (18*k)).ports 0 0).retired = false at off
    simp [Word.value,Run.cut,World.cut,off]
  obtain ⟨n,yes⟩ := occurs
  have ret (i) (hi : n ≤ i) := ((u.grows hi).port 0 0).retired yes
  refine ⟨⟨n,ret⟩,⟨n,?_⟩,u.settles,?_⟩
  · intro i late s
    have done := (((u.valid i).owners 0 0).ended (ret i late)).2.2 s
    have chain := (u.valid i).chain 0 0 s
    change ((u.cut i).link 0 s).published = a.total 0 s
    omega
  · rintro ⟨m,same⟩
    have eq : board a (18*m+2) = board a (18*m) :=
      congrArg (fun x => x.scan 0) (same _ _ (by omega) (by omega))
    have one : (board a (18*m+2)).cursor = 1 :=
      (pass a m (start a m) 2 (by decide)).row
    rw [eq,(start a m).row] at one
    contradiction

#assert_proof_axioms realMiss
#assert_proof_axioms obstructed
end Cases.Vote
end Q1.Progress
