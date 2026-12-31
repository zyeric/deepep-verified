import AHBreak

/-! Same initial state and first 18 attempted instructions. At the next
load, zero is a real stale sample, one is an in-range value never
reported, and two is the current report. -/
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

namespace Gap

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem histories :
    input.total 0 0 = 2 ∧ input.rows 0 0 = 0 ∧
    (sample 1).event 0 0 12 = some (.inspect 0 0 0 2) ∧
    (sample 1).event 0 0 13 = some (.skip 0 0) ∧
    (sample 1).event 0 0 14 = some (.inspect 0 1 1 2) ∧
    (sample 1).event 0 0 15 = some (.skip 0 1) ∧
    (sample 1).event 0 0 16 = some (.batchStore ((input.cfg 0 0).owner.report 0) 2) ∧
    report (sample 1) 0 0 0 16 = 0 ∧ report (sample 1) 0 0 0 17 = 2 ∧
    report (sample 1) 0 0 0 18 = 2 ∧
    ((sample 1).state 18).asks input (activeLane 0) ((sample 1).site 18) = some (.report 0 0 0) ∧
    raw (sample 1) 0 0 0 18 = 1 ∧
    (board (sample 1) 0 19).sample (activeLane 0) = some 1 := by decide +kernel

theorem same (x y : Nat) (i : Nat) (le : i ≤ 18) : (sample x).state i = (sample y).state i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have eq : (sample x).offer i = (sample y).offer i := by
      change choose x i = choose y i
      simp [choose,show i ≠ 18 by omega]
    rw [(sample x).next,(sample y).next]
    unfold Run.values Run.site
    rw [ih (by omega),eq]

theorem absent : ∀ i, report (sample 1) 0 0 0 i ≠ 1 := by
  obtain ⟨_,_,_,_,_,_,_,lo,hi,_⟩ := histories
  apply nonendpoint (k := 16)
  · exact fun i j le => (((sample 1).grows le).port 0 0).report 0
  · rw [lo]; decide
  · change 1 < report (sample 1) 0 0 0 17; rw [hi]; decide

theorem impossible : Breaks (sample 1) 0 18 := by
  apply breaksAt rfl (fits _)
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ask,value,_⟩ := histories
  obtain ⟨i,_,eq⟩ := h.scan 0 0 ask
  exact absent i (eq.trans value)

theorem staleRead : ReadAt (sample 0) 0 18 := by
  have site : (sample 0).site 18 = .scan 0 := rfl
  constructor
  · rintro s w ⟨j,loc,_⟩
    rw [site] at loc; contradiction
  · intro s r ask
    by_cases eq : activeLane s = activeLane 0
    · refine ⟨0,Nat.zero_le _,?_⟩
      unfold raw Run.values
      have req : ((sample 0).state 18).asks input (activeLane s) ((sample 0).offer 18).site =
          some (.report 0 r s) := ask
      have zero : ((sample 0).offer 18).sample (activeLane s) = some 0 := by
        change (choose 0 18).sample _ = _
        simp [choose,eq]
      simp only [World.values,req,ite_true,zero,Option.getD_some,Nat.zero_min]
      rfl
    · have none : ((sample 0).offer 18).sample (activeLane s) = none := by
        change (choose 0 18).sample _ = _
        simp [choose,eq]
      refine ⟨18,Nat.le_refl _,?_⟩
      rw [raw,Run.values,World.latestLane _ _ _ _ _ none]
      exact (Nat.min_self _).symm
  · intro _ _ full
    have small : (board (sample 0) 0 18).cursor = 0 := by decide +kernel
    omega

theorem stale : (board (sample 0) 0 19).sample (activeLane 0) = some 0 ∧
    report (sample 0) 0 0 0 18 = 2 ∧ ∃ t fs, Coupled (sample 0) 0 0 19 t fs :=
  ⟨by decide +kernel,by decide +kernel,exactPrefix _ rfl 0 0 _ (nextReads (fits _) staleRead)⟩

end Gap

#assert_proof_axioms Gap.impossible
#assert_proof_axioms Gap.stale
end Q1.Progress.CreditBridge.Lift
