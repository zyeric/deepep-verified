import ReportStall

namespace Q1.Progress.Extra.Reports
open Checkpoint
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)

variable {a : Input} (large : 4 < a.total 0 0)
include large

theorem clean (r : R) (s : S) (after : 2 ≤ r.val ∨ s = 1) :
    Response (trace a) (.scan 0) (atBoard (trace a) 0 (Report r s))
      (observed (trace a) 0 r s) := by
  intro hits
  apply hits.weaken
  intro i gate
  have now : ((trace a).offer i).sample (activeLane s) = none := by
    apply Classical.byContradiction
    intro lag
    obtain ⟨k,rfl,lane⟩ := oldAt i _ lag
    have same := Option.some.inj ((actualColumn _ _ gate).symm.trans (asks large k k _).2)
    have place : r = Rows.row k := by injection same
    rcases after with h | last
    · rw [place] at h; unfold Rows.row at h; simp only at h; omega
    · subst s; exact (by decide : activeLane 1 ≠ 0) lane
  exact ⟨gate,Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_of_eq (World.latestLane ((trace a).state i) a _ (.report 0 r s) _ now).symm)⟩

theorem rowZero :
    Response (trace a) (.scan 0) (atBoard (trace a) 0 (Report 0 0))
      (observed (trace a) 0 0 0) := by
  intro _ i
  let k := 2*i+1
  let j := 18*k+1
  have yes := pass large (start large k) 1 (by decide)
  have load : (board a j).flags = some (fun _ => false) := by
    rcases yes.flags with ⟨bad,_⟩ | ⟨_,e⟩
    · contradiction
    · exact e
  have now : ExactAt (trace a) j := by
    funext w l
    apply World.latestLane
    rw [inside a k 1 (by decide)]
    simp [show pos k = 3 by unfold k pos Rows.pos; omega]
  refine ⟨j,by unfold j k; omega,⟨?_,yes.live,yes.cursor,
    .inl (yes.fresh (Nat.le_refl _)),_,load,rfl⟩,?_⟩
  · exact congrArg Attempt.site (inside a k 1 (by decide))
  · unfold observed
    unfold ExactAt at now
    rw [now]; exact Nat.min_le_right _ _

theorem failure :
    ¬ Response (trace a) (.scan 0) (atBoard (trace a) 0 (Report 1 0))
      (observed (trace a) 0 1 0) := by
  intro ok
  have reads : ColumnReads (trace a) 0 0 := by
    intro r
    by_cases zero : r = 0
    · subst r; exact rowZero large
    by_cases one : r = 1
    · subst r; exact ok
    have z : r.val ≠ 0 := fun same => zero (Fin.ext same)
    have o : r.val ≠ 1 := fun same => one (Fin.ext same)
    exact clean large _ _ (.inl (by omega))
  obtain ⟨n,steady⟩ := (trace a).settles
  have flat : Plateau (trace a) n := ⟨fun i hi => steady i n hi (Nat.le_refl _)⟩
  obtain ⟨_,_,_,_,ready,_⟩ := full large flat
  have scheduleAt : (trace a).Schedules (.issue 0 0) := fun site _ => schedule a _ site rfl
  exact flat.blockIssue scheduleAt reads ready

theorem real :
    Eventually (fun k => let t := 18*k+pos k
      let word := Word.report 0 (Rows.row k) 0
      ((trace a).state t).asks a 0 ((trace a).site t) = some word ∧
      (trace a).values t word 0 = 0 ∧ word.value ((trace a).cut t) = 4 ∧
      ExactAt (trace a) (t+18)) := by
  obtain ⟨n,steady⟩ := (trace a).settles
  refine ⟨n,fun k hk => ⟨(asks large k k 0).2,old large k,?_,?_⟩⟩
  · have flat : Plateau (trace a) (18*k+pos k) := ⟨fun i hi => steady i _ (by omega) (by omega)⟩
    obtain ⟨_,_,_,rows,_⟩ := full large flat
    exact (rows (Rows.row k)).1
  · rw [show 18*k+pos k+18 = 18*(k+1)+pos k by omega]
    exact next a k

omit large in
/-- Two distinct infinite traces for *each* recorded channel. No
measurement or archived matching trace occurs in this construction. -/
theorem routed (c : D) :
    let input := Routed.recorded.slice c
    JointRetry (Rows.trace input) 18 ∧ Cases.neverDone (Rows.trace input) ∧
    (∀ i, ((Rows.trace input).cut i).exited 0 = false) ∧
    Eventually (fun i => Complete input (withVote ((Rows.trace input).cut i))) ∧
    JointRetry (trace input) 18 ∧ Cases.neverDone (trace input) ∧
    Eventually (fun i => Ready input ((trace input).cut i) (.issue 0 0)) := by
  let input := Routed.recorded.slice c
  obtain ⟨_,_,_,_,joint,_,bad,after⟩ := obstruction (Routed.demands c 0 0).2
  obtain ⟨n,enabled⟩ := after
  have exits := Rows.onlyExit input
  exact ⟨Rows.retry input,Rows.stuck input,exits.2.1,exits.1,joint,bad,n,fun i hi => (enabled i hi).1⟩

#assert_proof_axioms failure
#assert_proof_axioms real
#assert_proof_axioms routed
end Q1.Progress.Extra.Reports
