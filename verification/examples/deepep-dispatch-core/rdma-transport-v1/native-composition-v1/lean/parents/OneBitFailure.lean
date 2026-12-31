import ScanOneBit
import OnlyVote

namespace Q1.Progress.Extra.Rows
open Checkpoint

variable (a : Input)

theorem reset (k : Nat) : (board a (18*k)).empty = true := by
  cases k with
  | zero => rfl
  | succ k =>
    have off : (trace a).site (18*k+17) ≠ .scan 0 := by
      simp only [Run.site,outside,fresh,Drop.order]; split <;> simp_all
    have atEnd := pass (start a k) 16 (by decide)
    have nonempty : (board a (18*k+16)).empty ≠ true := by
      intro e
      exact atEnd.held (by have := small k; omega) ((Scanner.empty_iff _).mp e 30)
    have rowEnd : (board a (18*k+16)).cursor = 8 := atEnd.cursor
    have fired : (trace a).site (18*k+16) = .scan 0 :=
      congrArg Attempt.site (inside a k 16 (by decide))
    rw [show 18*(k+1) = 18*k+17+1 by omega,board,scanFrame 0 _ off,
      show 18*k+17 = 18*k+16+1 by omega,scanStep _ _ fired]
    change ((board a _).tick _ _).empty = true
    simp only [Scanner.tick,atEnd.live,Bool.false_eq_true,ite_false,rowEnd,Nat.lt_irrefl,
      Scanner.finish,nonempty]
    rfl

theorem rowZero :
    Response (trace a) (.scan 0) (atBoard (trace a) 0 (Vote 0)) (rowResult (trace a) 0 0) := by
  intro _ i
  let k := 2*i+1
  let j := 18*k+0
  have yes := start a k
  have clear : (board a (18*k)).flags = none := by
    rcases yes.flags with ⟨_,e⟩ | ⟨_,bad,_⟩
    · exact e
    · contradiction
  have now : ExactAt (trace a) j := by
    funext w l
    apply World.latestLane
    rw [inside a k 0 (by decide)]
    simp [show pos k = 2 by unfold k pos; omega]
  refine ⟨j,by unfold j k; omega,⟨?_,⟨yes.live,yes.cursor,clear⟩,reset a k⟩,?_⟩
  · exact congrArg Attempt.site (inside a k 0 (by decide))
  · intro l
    exact congrFun (congrFun now _ ) l

theorem laterRows (r : R) (after : 2 ≤ r.val) :
    Response (trace a) (.scan 0) (atBoard (trace a) 0 (Vote r)) (rowResult (trace a) 0 r) := by
  intro h
  apply h.weaken
  intro i gate
  refine ⟨gate,fun l => ?_⟩
  apply World.latestLane
  apply Classical.byContradiction
  intro lag
  obtain ⟨k,rfl,rfl⟩ := oldAt a _ _ lag
  have eq := Option.some.inj ((actualFlag _ _ gate 30).symm.trans (asks a k k 30).2)
  have same : r = row k := by injection eq
  rw [same] at after
  unfold row at after
  simp only at after
  omega

theorem columns (s) : ColumnReads (trace a) 0 s := by
  intro r h
  apply h.weaken
  intro i gate
  refine ⟨gate,?_⟩
  open N9.CoordinatorWindow.Projected in
    have clean : ((trace a).offer i).sample (activeLane s) = none := by
      apply Classical.byContradiction
      intro old
      obtain ⟨k,rfl,_⟩ := oldAt a _ _ old
      have eq := (actualColumn _ _ gate).symm.trans (asks a k k (activeLane s)).2
      cases eq
    unfold observed
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_eq
      (World.latestLane ((trace a).state i) a _ (.report 0 r s) _ clean).symm)

/-- All other retirement rows and all active report lanes meet their
respective checkpoint obligation. Freshness of row *one* misses exactly
the passes in which the preceding sample vector is empty. -/
theorem failure :
    ¬ Response (trace a) (.scan 0) (atBoard (trace a) 0 (Vote 1)) (rowResult (trace a) 0 1) := by
  intro ok
  have reads : FlagReads (trace a) 0 := by
    intro r
    by_cases zero : r = 0
    · subst r; exact rowZero a
    by_cases one : r = 1
    · subst r; exact ok
    have z : r.val ≠ 0 := fun same => zero (Fin.ext same)
    have o : r.val ≠ 1 := fun same => one (Fin.ext same)
    exact laterRows a r (by omega)
  obtain ⟨m,done⟩ := (onlyExit a).1
  obtain ⟨n,steady⟩ := (trace a).settles
  let t := max m n
  have flat : Plateau (trace a) t :=
    ⟨fun i hi => steady i t (by unfold t at *; omega) (Nat.le_max_right _ _)⟩
  have scheduleAt : (trace a).Schedules (.exit 0) := fun site _ => schedule a _ site rfl
  exact flat.blockExit scheduleAt reads ⟨alive a t,(done t (Nat.le_max_left _ _)).retired 0⟩

#assert_proof_axioms reset
#assert_proof_axioms rowZero
#assert_proof_axioms laterRows
#assert_proof_axioms columns
#assert_proof_axioms failure
end Q1.Progress.Extra.Rows
