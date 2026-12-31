import EVDomain
import AMFairCases

/-! An actual failed sender mark on the seven-token Q1 launch.
The selected attempt and both of its states survive a strict completion. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.MarkCase

open Q1.Progress.Evening (Current Provider)
open Independent (B)
open WireLog (stepAt stepAt_across stateAcross failedCAS_stutters stutters_iff)
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

def offer (i : Nat) : Choice :=
  let site : Site := match i with
    | 0 => .start 0 1
    | 1 => .start 0 0
    | 2 => .mark 0 1 0
    | 3 => .mark 0 0 0
    | _ => .idle
  ⟨0, fresh site⟩

def tape : Pair.Trace B := play B offer

def failedTick : Fin 4 := ⟨3, by decide⟩

theorem nonemptyInput :
    Independent.payload.Routed ∧ (∀ d, Output.Evening.Fits B d) ∧
      wants B 0 1 0 0 ∧ wants B 0 1 0 1 := by
  have first : wants B 0 1 0 0 := by
    unfold wants
    decide +kernel
  exact ⟨Independent.routed, Independent.fits, first, Independent.table.hits.1⟩

/-- Both tokens are packed. Tick two takes the empty lock for dense
ticket one. Dense ticket zero is still a genuine unmarked contender. -/
theorem contention :
    let a := B.slice 0
    let tx := (tape.state 3 0).tx 0
    a.ticket 0 0 0 = 0 ∧ a.ticket 0 0 1 = 1 ∧
      tx.packed 0 = true ∧ tx.packed 1 = true ∧
      (((tape.state 2 0).tx 0).lane 0).held = none ∧
      (tx.lane 0).held = some 1 := by
  decide +kernel

theorem failedMark : (stepAt tape failedTick).FailedCAS B 0 0 0 := by
  refine ⟨rfl, ?_, 1, contention.2.2.2.2.2, ?_⟩
  · change 0 ∈ (B.slice 0).tokens 0 0 ∧
      ((tape.state 3 0).tx 0).packed 0 = true ∧
      ¬ (((tape.state 3 0).tx 0).lane 0).board.covers ((B.slice 0).ticket 0 0 0)
    exact ⟨by decide +kernel, contention.2.2.1, by decide +kernel⟩
  · change 1 ≠ (B.slice 0).ticket 0 0 0
    rw [contention.1]
    decide

theorem failedStutters : (stepAt tape failedTick).stutters :=
  failedCAS_stutters tape 3 0 0 0 failedMark

theorem failedPairedStutter : tape.state 4 = tape.state 3 :=
  (stutters_iff tape 3).mp failedStutters

theorem failedHasNoRead (l : L) : (stepAt tape failedTick).read B l = none := rfl

theorem tapeCurrent (n : Nat) : Current tape n := by
  intro c i _
  funext w l
  apply World.latestLane
  change ((offer i).atChannel c).sample l = none
  unfold Choice.atChannel
  split <;> rfl

theorem tapeProvider (n : Nat) : Provider tape n :=
  Q1.Progress.Evening.provideCurrent rfl (tapeCurrent n)

/-- Equal states at the failed tick do not erase the offered mark.
The entire view, including the selected choice, is retained. -/
theorem failedAcross {w : Pair.Trace B} (same : Viability.PairedSame tape w 4) :
    stepAt tape failedTick = stepAt w failedTick ∧
      (stepAt w failedTick).FailedCAS B 0 0 0 ∧
      (stepAt w failedTick).stutters := by
  have eq := stepAt_across same failedTick
  refine ⟨eq, ?_, ?_⟩
  · simpa only [← eq] using failedMark
  · simpa only [← eq] using failedStutters

/-- A single strict completion retains the failed step, both states and
the raw choice, and establishes success on that very continuation. -/
theorem completionWithFailure :
    ∃ w m, Viability.PairedSame tape w 4 ∧ 4 < m ∧ ProgressTo w m ∧
      stepAt tape failedTick = stepAt w failedTick ∧
      (stepAt w failedTick).FailedCAS B 0 0 0 ∧
      w.state 4 = w.state 3 ∧
      Success Independent.payload Independent.fits w m := by
  obtain ⟨w, m, same, progress⟩ := progressExtension (tapeProvider 4)
  obtain ⟨eq, failed, still⟩ := failedAcross same
  have pending : Unfinished w 4 1 := by
    intro done
    have exit : ((w.state 4 1).scan 0).exited = true := done.exited 0
    rw [← stateAcross same (Nat.le_refl 4)] at exit
    have initial : ((tape.state 4 1).scan 0).exited = false := by decide +kernel
    exact Bool.false_ne_true (initial.symm.trans exit)
  obtain ⟨i, changeAt, before, _, _⟩ := progress.change 1 4 pending
  exact ⟨w, m, same, Nat.lt_of_le_of_lt changeAt.1 before, progress, eq, failed,
    (stutters_iff w 3).mp still,
    build Independent.payload Independent.fits (progress.readings m) progress.first⟩

#assert_proof_axioms nonemptyInput
#assert_proof_axioms contention
#assert_proof_axioms failedMark
#assert_proof_axioms failedPairedStutter
#assert_proof_axioms failedHasNoRead
#assert_proof_axioms failedAcross
#assert_proof_axioms completionWithFailure
#print axioms completionWithFailure
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.MarkCase
