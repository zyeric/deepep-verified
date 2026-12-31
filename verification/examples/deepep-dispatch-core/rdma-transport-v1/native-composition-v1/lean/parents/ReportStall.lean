import ReportVote

namespace Q1.Progress.Extra.Reports
open N9.CoordinatorWindow.Projected (activeLane laneSource)
open Checkpoint

variable {a : Input} (large : 4 < a.total 0 0)

theorem oldAt (i l) (old : ((trace a).offer i).sample l ≠ none) :
    ∃ k, i = 18*k+pos k ∧ l = 0 := by
  change (attempt a i).sample l ≠ none at old
  simp only [attempt] at old
  split at old
  · exact (old rfl).elim
  · simp only at old
    split at old
    · rename_i hit
      exact ⟨i/18,by have := hit.1; omega,hit.2⟩
    · contradiction

theorem next (a : Input) (k : Nat) : ExactAt (trace a) (18*(k+1)+pos k) := by
  have evenOdd : pos k ≠ pos (k+1) := by unfold pos Rows.pos; omega
  have bound := small k
  funext w l
  apply World.latestLane
  rw [inside a (k+1) (pos k) (by omega)]
  simp [evenOdd]

include large
theorem asks (k p : Nat) (l : L) :
    let i := 18*k+pos p
    (trace a).site i = .scan 0 ∧
    ((trace a).state i).asks a l ((trace a).site i) =
      some (.report 0 (Rows.row p) (laneSource l)) := by
  have bound := small p
  have site : (trace a).site (18*k+pos p) = .scan 0 :=
    congrArg Attempt.site (inside a k (pos p) (by omega))
  refine ⟨site,?_⟩
  rw [site]
  have odd : pos p%2 = 1 := by unfold pos Rows.pos; omega
  have atRow : (⟨pos p/2,by omega⟩ : R) = Rows.row p := by
    apply Fin.ext; simp only [pos,Rows.pos,Rows.row]; omega
  rw [← atRow]
  exact (pass large (start large k) (pos p) (by omega)).demand odd _ _ rfl l

theorem retry : JointRetry (trace a) 18 := by
  intro i
  by_cases now : ∀ l, ((trace a).offer i).sample l = none
  · exact ⟨i,Nat.le_refl _,Nat.le_add_right _ _,rfl,fun _ => rfl,
      funext fun w => funext fun l => World.latestLane _ _ _ _ _ (now l)⟩
  have someOld : ∃ l, ((trace a).offer i).sample l ≠ none :=
    Classical.byContradiction fun no => now (fun l => Classical.byContradiction fun ne => no ⟨l,ne⟩)
  obtain ⟨l,lag⟩ := someOld
  obtain ⟨k,rfl,_⟩ := oldAt i l lag
  exact ⟨18*(k+1)+pos k,by omega,by omega,
    ((asks large (k+1) k 0).1).trans (asks large k k 0).1.symm,
    fun l => (asks large (k+1) k l).2.trans (asks large k k l).2.symm,next a k⟩

theorem old (k) : (trace a).values (18*k+pos k) (.report 0 (Rows.row k) 0) 0 = 0 := by
  have ask : ((trace a).state (18*k+pos k)).asks a 0 (.scan 0) =
      some (.report 0 (Rows.row k) 0) := by
    have e := (asks large k k 0).2
    rw [(asks large k k 0).1] at e
    exact e
  have bound := small k
  simp [Run.values,inside a k (pos k) (by omega),World.values,ask]

theorem flags : FlagReads (trace a) 0 := by
  intro r repeated
  apply repeated.weaken
  intro i gate
  refine ⟨gate,fun l => ?_⟩
  apply World.latestLane
  apply Classical.byContradiction
  intro stale
  obtain ⟨k,rfl,_⟩ := oldAt i l stale
  have impossible := (actualFlag _ _ gate l).symm.trans (asks large k k l).2
  cases impossible

theorem elsewhere (i) (off : (trace a).site i ≠ .scan 0) : ExactAt (trace a) i := by
  funext w l
  apply World.latestLane
  apply Classical.byContradiction
  intro someValue
  obtain ⟨k,rfl,_⟩ := oldAt i l someValue
  exact off (asks large k k l).1

theorem quiet {n} (steady : Plateau (trace a) n) : Quiet a 0 ((trace a).cut n) := by
  intro k outside
  apply steady.silent k (fun site _ => schedule a _ site rfl)
  refine needsOfSite _ ?_
  intro i rel
  apply elsewhere large i
  intro hit
  rw [hit,outside] at rel
  contradiction

theorem full {n} (steady : Plateau (trace a) n) :
    let q := (trace a).cut n
    (q.link 0 0).ready = 4 ∧ (q.link 0 0).sent = 4 ∧ (q.link 0 0).published = 4 ∧
      (∀ r, (q.port 0 r).report 0 = 4 ∧ (q.port 0 r).retired = false) ∧
      Ready a q (.issue 0 0) ∧ (q.link 0 0).issued = 0 ∧ (q.link 0 0).applied = 0 := by
  let q := (trace a).cut n
  have stop := quiet large steady
  have v := (trace a).valid n
  have paid : (q.link 0 0).issued = 0 := unpaid large n
  obtain ⟨rev,capacity,bound⟩ := within (unpaid large n)
  have live := (waitingLive v (Nat.lt_of_le_of_lt bound large)).2
  have pending : q.joined 0 = false := by
    cases eq : q.joined 0
    · rfl
    · exact (Nat.not_lt_of_ge capacity ((v.packed 0 eq 0).symm ▸ large)).elim
  have ready : (q.link 0 0).ready = 4 := by
    apply Nat.le_antisymm capacity
    apply Nat.le_of_not_gt
    intro room
    apply stop (.pack 0) rfl
    refine ⟨pending,fun d behind => ?_⟩
    by_cases zero : d = 0
    · subst d; exact Nat.lt_of_lt_of_le room (Nat.le_add_left _ _)
    · exact otherSpace v stop d 0 zero behind
  have wires := v.links 0 0
  have sent : (q.link 0 0).sent = 4 := by
    have even : (q.link 0 0).sent % 2 = 0 :=
      ((trace a).sound n).wire 0 0 |>.aligned
        (Nat.lt_of_le_of_lt (Nat.le_trans wires.submitted capacity) large)
    have gap : ¬ (q.link 0 0).sent + 2 ≤ (q.link 0 0).ready :=
      fun lag => stop (.send 0 0) rfl ⟨Nat.lt_of_lt_of_le (show (q.link 0 0).sent < (q.link 0 0).sent + 2 by omega) lag,.inl lag⟩
    have le : (q.link 0 0).sent ≤ (q.link 0 0).ready := wires.submitted
    omega
  have pub : (q.link 0 0).published = 4 :=
    (Nat.le_antisymm wires.visible (Nat.le_of_not_gt (stop (.deliver 0 0) rfl))).trans sent
  have rows := fun r => caught v stop 0 r 0
  exact ⟨ready,sent,pub,fun r => ⟨(rows r).trans pub,live r⟩,
    ⟨Nat.lt_of_le_of_lt bound large,by change (q.link 0 0).issued + 2 ≤ (q.link 0 0).published; omega,
      rows⟩,paid,rev⟩

theorem obstruction :
    (trace a).state 0 = World.initial a ∧ (trace a).Workers ∧
      (trace a).FairKind .transport ∧ (trace a).FairKind .copy ∧ JointRetry (trace a) 18 ∧
      FlagReads (trace a) 0 ∧ Cases.neverDone (trace a) ∧
      Eventually (fun i =>
        let q := (trace a).cut i
        Ready a q (.issue 0 0) ∧
        (∀ r, (q.port 0 r).report 0 = 4 ∧ (q.port 0 r).retired = false) ∧
        (q.link 0 0).published = 4 ∧ (q.link 0 0).issued = 0 ∧ (q.link 0 0).applied = 0) := by
  obtain ⟨n,steady⟩ := (trace a).settles
  refine ⟨rfl,Run.workers_iff.mpr (schedule a _),schedule a _,schedule a _,retry large,
    flags large,?_,n,?_⟩
  · intro i done
    have bound := (within (unpaid large i)).2.2
    rw [(done.links 0 0).2.2.1] at bound
    omega
  · intro i hi
    have flat : Plateau (trace a) i := ⟨fun j late => steady j i (by omega) hi⟩
    obtain ⟨_,_,pub,rows,enabled,zero,none⟩ := full large flat
    exact ⟨enabled,rows,pub,zero,none⟩

#assert_proof_axioms retry
#assert_proof_axioms flags
#assert_proof_axioms full
#assert_proof_axioms obstruction
end Q1.Progress.Extra.Reports
