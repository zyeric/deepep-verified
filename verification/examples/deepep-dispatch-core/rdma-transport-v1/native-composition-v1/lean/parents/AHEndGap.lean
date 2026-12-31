import AHBreak

/-! The first sixteen scan ticks on an empty input retain a divergent
lane vote. The active lanes can skip all eight rows while another lane
visits one report. The next close is the first incompatible step. -/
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

namespace SplitVote

abbrev input := Cases.vacant.slice 0

def choose (i : Nat) : Attempt :=
  if h : i < 8 then fresh (.run 0 ⟨i,h⟩)
  else ⟨.scan 0,fun l => if i = 8 ∧ l = 30 then some 0 else none⟩

def run : Run input := driveRun .initial choose

set_option maxRecDepth 16000 in
theorem diverge :
    ((run.state 8).ports 0 0).retired = true ∧
    run.values 8 (.retired 0 0) 30 = 0 ∧
    run.values 8 (.retired 0 0) (activeLane 0) = 1 ∧
    (board run 0 24).cursor = 8 ∧ (board run 0 24).exited = false ∧
    (board run 0 24).sample (activeLane 0) = none ∧
    (board run 0 24).sample (activeLane 1) = none ∧
    (board run 0 24).sample 30 = some 0 ∧ (board run 0 24).empty = false ∧
    (board run 0 25).exited = false ∧ (board run 0 25).cursor = 0 := by decide +kernel

set_option maxRecDepth 16000 in
theorem before : ∀ j : Fin 24, (board run 0 j.val).cursor < 8 := by decide +kernel

theorem fits : Reads run 0 24 := by
  intro i hi
  have now (s : S) (w : Word) : run.values i w (activeLane s) = w.value (run.cut i) := by
    apply World.latestLane
    change (choose i).sample (activeLane s) = none
    have ne : activeLane s ≠ 30 := by rcases two s with rfl|rfl <;> decide
    unfold choose
    split
    · rfl
    · simp [ne]
  constructor
  · intro s _ _
    exact ⟨i,Nat.le_refl i,(now 0 (.credit 0 s)).symm⟩
  · intro s r _
    refine ⟨i,Nat.le_refl i,?_⟩
    rw [raw,now]
    exact (Nat.min_self _).symm
  · intro _ _ full
    have notYet : (board run 0 i).cursor < 8 := before ⟨i,hi⟩
    omega

theorem impossible : Breaks run 0 24 := by
  apply breaksAt rfl fits
  intro h
  obtain ⟨_,_,_,full,live,blank,_,_,no,_⟩ := diverge
  exact Bool.false_ne_true (no.symm.trans (h.exit rfl live full 0 blank))

end SplitVote

#assert_proof_axioms SplitVote.impossible
end Q1.Progress.CreditBridge.Lift
