import RowVote

namespace Q1.Progress.Extra

/-- Every attempted instruction has a witness within the bound: same
site, exactly the same requested address in each lane (or both absent),
and a joint vector of current values in that single attempt. -/
def JointRetry {a : Input} (u : Run a) (bound : Nat) :=
  ∀ i, ∃ j, i ≤ j ∧ j ≤ i + bound ∧ u.site j = u.site i ∧
    (∀ l, (u.state j).asks a l (u.site j) = (u.state i).asks a l (u.site i)) ∧
    ExactAt u j

theorem JointRetry.pointwise {a : Input} {u : Run a} {n} (h : JointRetry u n) : u.Retry n := by
  intro i w l ask
  obtain ⟨j,lo,hi,_,same,now⟩ := h i
  exact ⟨j,lo,hi,(same l).trans ask,congrFun (congrFun now w) l⟩

namespace Rows
variable (a : Input)

theorem oldAt (i l) (old : ((trace a).offer i).sample l ≠ none) :
    ∃ k, i = 18*k + pos k ∧ l = 30 := by
  change (attempt a i).sample l ≠ none at old
  simp only [attempt] at old
  split at old
  · exact (old rfl).elim
  · simp only at old
    split at old
    · rename_i hit
      exact ⟨i/18,by have := hit.1; omega,hit.2⟩
    · contradiction

theorem asks (k p : Nat) (l : L) :
    let i := 18*k+pos p
    (trace a).site i = .scan 0 ∧
    ((trace a).state i).asks a l ((trace a).site i) = some (.retired 0 (row p)) := by
  have bound := small p
  have site : (trace a).site (18*k+pos p) = .scan 0 :=
    congrArg Attempt.site (inside a k (pos p) (by omega))
  refine ⟨site,?_⟩
  rw [site]
  have even : pos p%2 = 0 := by unfold pos; omega
  have atRow : (⟨pos p/2,by omega⟩ : R) = row p := by
    apply Fin.ext; simp [pos,row]
  rw [← atRow]
  exact (pass (start a k) (pos p) (by omega)).demand even _ _ rfl l

theorem old (k) :
    (trace a).values (18*k+pos k) (.retired 0 (row k)) 30 = 0 := by
  have ask := (asks a k k 30).2
  rw [(asks a k k 30).1] at ask
  have bound := small k
  simp [Run.values,inside a k (pos k) (by omega),World.values,ask]

theorem new (k : Nat) : ExactAt (trace a) (18*(k+1)+pos k) := by
  have evenOdd : pos k ≠ pos (k+1) := by unfold pos; omega
  have bound := small k
  funext w l
  apply World.latestLane
  rw [inside a (k+1) (pos k) (by omega)]
  simp [evenOdd]

theorem retry : JointRetry (trace a) 18 := by
  intro i
  by_cases now : ∀ l, ((trace a).offer i).sample l = none
  · exact ⟨i,Nat.le_refl _,Nat.le_add_right _ _,rfl,fun _ => rfl,
      funext fun w => funext fun l => World.latestLane _ _ _ _ _ (now l)⟩
  have someOld : ∃ l, ((trace a).offer i).sample l ≠ none :=
    Classical.byContradiction fun no => now (fun l => Classical.byContradiction fun ne => no ⟨l,ne⟩)
  obtain ⟨l,lag⟩ := someOld
  obtain ⟨k,rfl,_⟩ := oldAt a i l lag
  exact ⟨18*(k+1)+pos k,by omega,by omega,((asks a (k+1) k 0).1).trans (asks a k k 0).1.symm,
    fun l => (asks a (k+1) k l).2.trans (asks a k k l).2.symm,new a k⟩

theorem stuck : Cases.neverDone (trace a) :=
  fun i h => Bool.false_ne_true ((alive a i).symm.trans (h.exited 0))

theorem obstruction :
    (trace a).state 0 = World.initial a ∧ (trace a).Workers ∧
      (trace a).FairKind .transport ∧ (trace a).FairKind .copy ∧ JointRetry (trace a) 18 ∧
      ¬ Responsive (trace a) ∧ Cases.neverDone (trace a) := by
  have work := Run.workers_iff.mpr (schedule a .instruction)
  refine ⟨rfl,work,schedule a _,schedule a _,retry a,?_,stuck a⟩
  intro provider
  obtain ⟨n,h⟩ := (show Intermittent (trace a) from
    ⟨work,provider,schedule a _,schedule a _⟩).completes
  exact stuck a n (h n (Nat.le_refl _))

#assert_proof_axioms JointRetry.pointwise
#assert_proof_axioms old
#assert_proof_axioms new
#assert_proof_axioms obstruction
end Rows
end Q1.Progress.Extra
