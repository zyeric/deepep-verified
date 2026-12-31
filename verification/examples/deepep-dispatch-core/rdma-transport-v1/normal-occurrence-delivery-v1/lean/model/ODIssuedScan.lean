import ODSweepCounter

/-! The actual program counter counts issued opportunities. While the scan is
live, two steps per row and one closing step make a 17-grant period.
After exit there is no probe even if grants keep coming. -/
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

abbrev reg (v : Pair.Trace B) (c d : D) (i : Nat) := (v.state i c).scan d

def Probe (v : Pair.Trace B) (g : Crew.Dispatch) (c d : D) (i : Nat) (r : R) :=
  g i = some (coord c d) ∧ (reg v c d i).exited = false ∧ count g c d i % 17 = 2*r.val

theorem priorLive (now : (reg v c d (i+1)).exited = false) :
    (reg v c d i).exited = false := by
  apply Bool.eq_false_iff.mpr
  intro halted
  have kept : reg v c d (i+1) = reg v c d i := by
    change (((v.channel c).state (i+1)).scan d) = _
    by_cases on : (v.channel c).site i = .scan d
    · rw [scanning on]
      change (reg v c d i).tick _ _ = _
      simp [Scanner.tick,halted]
    exact frame on
  exact Bool.noConfusion (halted.symm.trans ((congrArg Scanner.exited kept).symm.trans now))

theorem liveBefore (now : (reg v c d i).exited = false) (le : j ≤ i) :
    (reg v c d j).exited = false := by
  induction le with
  | refl => exact now
  | step _ ih => exact ih (priorLive now)

theorem inc (on : g i = some (coord c d)) :
    count g c d (i+1) = count g c d i + 1 := by rw [count,Crew.pc,ite_eq_left on]

theorem hold (off : g i ≠ some (coord c d)) :
    count g c d (i+1) = count g c d i := by rw [count,Crew.pc,ite_eq_right off]

theorem step (f : Crew.Follows v g) (live : (reg v c d i).exited = false)
    (on : g i = some (coord c d)) :
    reg v c d (i+1) = (reg v c d i).tick ((v.state i c).ports d)
      (scanRead ((v.channel c).values i) d) :=
  scanning (selected (c := c) f live on)

theorem still (f : Crew.Follows v g) (off : g i ≠ some (coord c d)) :
    reg v c d (i+1) = reg v c d i :=
  frame (u := v.channel c) (d := d) (i := i) (fun site => off (granted (c := c) f site))

private theorem tickPhase (b : Scanner) (p : Ports) (o : ScanRead)
    (start : b.exited = false) (cont : (b.tick p o).exited = false)
    (pc : phase b = i % 17) :
    phase (b.tick p o) = (i+1) % 17 := by
  by_cases room : b.cursor < 8
  · rw [(Viability.phase_next start room p o).1]
    have small : phase b < 16 := by
      unfold phase
      have := Bool.toNat_le b.flags.isSome
      omega
    omega
  have last : i % 17 = 16 := by unfold phase at pc; omega
  have low : (i+1) % 17 = 0 := by omega
  cases cleared : b.empty
  · simp [Scanner.tick,start,room,Scanner.finish,cleared,phase,low]
  simp [Scanner.tick,start,room,Scanner.finish,cleared] at cont

theorem pcPhase (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (live : (reg v c d i).exited = false) :
    phase (reg v c d i) = count g c d i % 17 := by
  induction i with
  | zero => unfold reg; rw [cold]; rfl
  | succ i ih =>
    have prev := priorLive live
    by_cases grant : g i = some (coord c d)
    · rw [inc grant,step f prev grant]
      rw [step f prev grant] at live
      exact tickPhase _ _ _ prev live (ih prev)
    rw [still f grant,hold grant]
    exact ih prev

theorem probeIff (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g) :
    Probe v g c d i r ↔ ((v.channel c).site i = .scan d ∧ row (reg v c d i) = some r) := by
  constructor
  · rintro ⟨on,live,tag⟩
    obtain ⟨cursor,off⟩ := Viability.phase_here (r := r) ((pcPhase cold f live).trans tag)
    exact ⟨selected f live on,row_of_probe live off cursor⟩
  rintro ⟨site,here⟩
  have live : (reg v c d i).exited = false := (probe_of_row here).1
  exact ⟨granted (c := c) f site,live,(pcPhase cold f live).symm.trans (phaseAt here)⟩

theorem readIff (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g) (l : L) :
    Probe v g c d i r ↔ AtRead (v.channel c) i (.retired d r) l := by
  rw [probeIff cold f]
  exact ⟨fun h => asks (c := c) h.1 h.2 l,read⟩

#assert_proof_axioms priorLive
#assert_proof_axioms liveBefore
#assert_proof_axioms pcPhase
#assert_proof_axioms probeIff
#assert_proof_axioms readIff
#print axioms pcPhase
#print axioms readIff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep.Issued
