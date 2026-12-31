import AHContinue

/-! No seal has failed yet at 23. Nevertheless the last saved flag
already makes an exact completion impossible. The prefix one step
earlier is recoverable. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)


namespace SplitVote
open Recovery (Viable Possible Free Good Near)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem almost :
    (board run 0 22).cursor = 7 ∧ (board run 0 22).flags.isNone = true ∧
    (board run 0 22).sample (activeLane 0) = none ∧
    (board run 0 22).sample 30 = some 0 ∧ ((run.state 22).ports 0 7).retired = true ∧
    (board run 0 23).cursor = 7 ∧ (board run 0 23).exited = false ∧
    ((board run 0 23).flags.map (fun f => f (activeLane 0))) = some true ∧
    (board run 0 23).sample (activeLane 0) = none ∧
    (board run 0 23).sample 30 = some 0 := by
  decide +kernel

theorem salvageable : Possible run 0 22 ∧ ¬Compatible (board run 0 22) := by
  obtain ⟨last,empty,blank,voted,_⟩ := almost
  have no := Option.isNone_iff_eq_none.mp empty
  refine ⟨⟨fun j lt => fits j (by omega),.inl (.inr ⟨by omega,no⟩)⟩,?_⟩
  intro compatible
  have bad := (compatible 0 blank (by simp [no]) 30).1
  rw [voted] at bad; contradiction

theorem doomed : ¬ Viable (board run 0 23) := by
  obtain ⟨_,_,_,_,_,last,live,held,blank,voted⟩ := almost
  obtain ⟨f,eq,on⟩ := Option.map_eq_some_iff.mp held
  rintro (((stop|compatible)|room)|small)
  · contradiction
  · have bad := (compatible 0 blank (by
      intro g same; obtain rfl := Option.some.inj (same.symm.trans eq); exact on) 30).1
    rw [voted] at bad; contradiction
  · have wrong := room.2
    rw [eq] at wrong; contradiction
  omega

theorem trapped (v : Run input) (same : Same run v 23) (le : 23 ≤ n)
    (done : Complete input (v.cut n)) : ¬ Exact v c 0 n :=
  fun active => doomed (Recovery.forced same le done active).2

theorem other : ∀ n, Possible run 1 n := by
  intro n
  have sites (j : Nat) : run.site j ≠ .scan 1 ∧ ∀ s t, run.site j ≠ .start s t := by
    change (choose j).site ≠ .scan 1 ∧ ∀ s t, (choose j).site ≠ .start s t
    unfold choose
    split <;> exact ⟨by simp [fresh],fun _ _ => by simp [fresh]⟩
  refine ⟨?_,.inl (.inl (.inr (Together.compatible ?_)))⟩
  · intro i _
    refine ⟨?_,?_,?_⟩
    · rintro s w ⟨t,loc,_⟩
      exact ((sites i).2 _ _ loc).elim
    · intro s r ask; exact ((sites i).1 (reportSite ask)).elim
    intro loc; exact ((sites i).1 loc).elim
  exact together _ 1 rfl (fun j _ site => ((sites j).1 site).elim)

#assert_proof_axioms salvageable
#assert_proof_axioms doomed
#assert_proof_axioms trapped
end SplitVote
end Q1.Progress.CreditBridge.Lift
