import BExecute

/-! The horizon is the first joint End on successful probes. On an
unfinished probe only the bounded interval through twice the fuel is
ruled out. The unbounded run remains fair in either case. -/
namespace Q1.Progress.Native.Joint.Execute
open Evaluate (Result evaluate probe probe_eq loop Probe advance_eq)

theorem loop_min {a : Input} {x : World} (cold : World.Reach a x) (fuel : Nat)
    (p : Probe) (start : p.world = (roundRun cold).state p.attempts)
    (i : Nat) (le : p.attempts ≤ i) (done : Complete a ((roundRun cold).cut i)) :
    (loop a (roster a) p fuel).attempts ≤ i := by
  induction fuel generalizing p with
  | zero => exact le
  | succ fuel ih =>
    simp only [loop]
    split
    · exact le
    · rename_i busy
      have later : p.attempts < i := by
        apply Nat.lt_of_le_of_ne le
        intro same
        apply busy
        apply (p.done_iff a).mpr
        rw [start,same]
        exact done
      refine ih _ ?_ later
      let u := roundRun cold
      change Evaluate.advance a p.world _ (current (p.world.cut a)) = u.state (p.attempts+1)
      rw [start,u.next,show u.values p.attempts = current (u.cut p.attempts)
        from World.latestValues _ _ _]
      exact advance_eq ((u.sound p.attempts).step _ _).sound

variable {B : Launch} {label : String} {fuel n : Nat}

theorem necessary (label : String) (fuel : Nat) (endAt : End (actual B) n) (c : D) :
    (evaluate label B c fuel).attempts ≤ localIndex c n ∧
      (localIndex c n ≤ fuel → (evaluate label B c fuel).complete = true) := by
  let a := B.slice c
  let u := localRuns B c
  let p := probe a (World.initial a) fuel
  have done : Complete a (u.cut (localIndex c n)) := by
    have same : ((actual B).channel c).state n = u.state (localIndex c n) :=
      (alternating (started B) c).clock n
    rw [Run.cut,← same]
    exact endAt.done.complete c
  have bound : p.attempts ≤ localIndex c n :=
    loop_min (x := World.initial a) .initial fuel ⟨0,_⟩ rfl _ (Nat.zero_le _) done
  refine ⟨bound,?_⟩
  intro enough
  apply (p.done_iff a).mpr
  have facts := probe_eq (a := a) .initial fuel
  by_cases early : p.attempts < fuel
  · exact facts.2.2 early
  · have atN : p.world = u.state (localIndex c n) :=
      (show p.world = u.state p.attempts from facts.2.1).trans (congrArg u.state (by omega))
    rw [atN]
    exact done

theorem firstEnd (ok : (run label B fuel).complete = true) (n : Nat) :
    End (actual B) n ↔ (run label B fuel).horizon ≤ n := by
  constructor
  · intro complete
    have a := (necessary label fuel complete 0).1
    have b := (necessary label fuel complete 1).1
    have pos := complete.done.nonempty
    simp only [run,localIndex,Fin.val_zero,Fin.val_one] at a b ⊢
    omega
  · intro le
    exact atEnd rfl (persists _ rfl (honest ok).done le)

theorem within (label : String) (B : Launch) (fuel : Nat) :
    (run label B fuel).complete = true ↔ ∃ n, n ≤ 2*fuel ∧ End (actual B) n := by
  constructor
  · intro ok
    have small (c) : (evaluate label B c fuel).attempts ≤ fuel :=
      (probe_eq (a := B.slice c) .initial fuel).1
    have yes := honest ok
    have limit : 0 < fuel := by
      have h : (evaluate label B 0 fuel).complete = true :=
        (Bool.and_eq_true_iff.mp (show ((evaluate label B 0 fuel).complete &&
          (evaluate label B 1 fuel).complete) = true from ok)).1
      cases fuel with
      | zero => exact (Bool.false_ne_true h).elim
      | succ => omega
    refine ⟨_,?_,yes.toEnd⟩
    have lo := small 0
    have hi := small 1
    simp only [run]
    omega
  · rintro ⟨n,bound,finish⟩
    apply Bool.and_eq_true_iff.mpr
    exact ⟨(necessary label fuel finish 0).2 (by unfold localIndex; omega),
      (necessary label fuel finish 1).2 (by unfold localIndex; omega)⟩

#assert_proof_axioms loop_min
#assert_proof_axioms necessary
#assert_proof_axioms firstEnd
#assert_proof_axioms within
end Q1.Progress.Native.Joint.Execute
