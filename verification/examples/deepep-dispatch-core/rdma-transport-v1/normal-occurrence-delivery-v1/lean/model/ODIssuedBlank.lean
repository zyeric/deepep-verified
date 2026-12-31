import ODIssuedRead
import ODIssuedRounds

/-! Reconstruct private blank bits on the given run, from the original
unmodified dispatch, ports at issue, and choices in this iteration. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep.Issued
open Q1.OccurrenceDelivery.SourceCall.Retry
open Q1.Progress.Evening (AtRead)
open Viability (phase blank)
open N9.CoordinatorWindow.Projected (activeLane)
open CommVerify.EventGraph (Execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 5100000

variable {B : Launch} {v : Pair.Trace B} {g : Crew.Dispatch} {c d : D} {i j : Nat}
    {l : L} {r : R} {X : Execution Pulse.Node Nat}


private theorem heldVisit {b : Scanner} {p : Ports} {o : ScanRead} {f : L → Bool}
    (live : b.exited = false) (room : b.cursor < 8) (flags : b.flags = some f) (l : L) :
    blank (b.tick p o) l = blank b l := by
  simp only [Scanner.tick,live,Bool.false_eq_true,↓reduceIte,room,flags]
  exact Viability.blankVisit flags _ _ _ l

private theorem resetVisit {b : Scanner} {p : Ports} {o : ScanRead}
    (live : b.exited = false) (stop : ¬ b.cursor < 8)
    (cont : (b.tick p o).exited = false) (l : L) :
    blank (b.tick p o) l = true := by
  cases clear : b.empty
  · simp [Scanner.tick,live,stop,Scanner.finish,clear,blank]
  simp [Scanner.tick,live,stop,Scanner.finish,clear] at cont

private theorem runningStep (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (live : (reg v c d i).exited = false) (on : g i = some (coord c d))
    (room : (reg v c d i).cursor < 8) (l : L) :
    blank (reg v c d (i+1)) l = true ↔
      blank (reg v c d i) l = true ∧ This g (Raw v) c d i l := by
  have pos := pcPhase cold f live
  cases flags : (reg v c d i).flags with
  | some h =>
    have none : This g (Raw v) c d i l := by
      intro r _ tag
      simp [phase,flags] at pos
      omega
    rw [step f live on, heldVisit live room flags, and_iff_left none]
  | none =>
    let r : R := ⟨(reg v c d i).cursor,room⟩
    have tag : count g c d i % 17 = 2*r.val := by
      rw [← pos]; simp [phase,flags,r]
    have hit : Probe v g c d i r := ⟨on,live,tag⟩
    rw [nextBlank cold f hit]
    refine and_congr_right fun _ => ?_
    constructor
    · intro quiet a _ eq
      have same : a = r := Fin.ext (by omega)
      exact same.symm ▸ quiet
    exact fun all => all r on tag

theorem blankIff (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (live : (reg v c d i).exited = false) (l : L) :
    blank (reg v c d i) l = true ↔ Quiet g (Raw v) c d i l := by
  induction i with
  | zero =>
    constructor
    · intro _ j r h; exact False.elim (Nat.not_lt_zero _ h.1)
    intro _
    unfold reg; rw [cold]; rfl
  | succ i ih =>
    have prev := priorLive live
    by_cases on : g i = some (coord c d)
    · have pos := pcPhase cold f prev
      by_cases room : (reg v c d i).cursor < 8
      · have small : count g c d i % 17 < 16 := by
          rw [← pos]
          unfold phase
          have := Bool.toNat_le (reg v c d i).flags.isSome
          omega
        have same : count g c d (i+1) / 17 = count g c d i / 17 := by rw [inc on]; omega
        rw [runningStep cold f prev on room,quietStep same,ih prev]
      have next : count g c d i / 17 < count g c d (i+1) / 17 := by
        rw [inc on]; unfold phase at pos; omega
      rw [step f prev on] at live ⊢
      exact ⟨fun _ => quietReset next,fun _ => resetVisit prev room live l⟩
    have no : This g (Raw v) c d i l := fun _ hit => False.elim (on hit)
    have same := congrArg (fun k => k / 17) (hold on)
    rw [still f on,quietStep same,and_iff_left no,ih prev]

#assert_proof_axioms blankIff
#print axioms blankIff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep.Issued
