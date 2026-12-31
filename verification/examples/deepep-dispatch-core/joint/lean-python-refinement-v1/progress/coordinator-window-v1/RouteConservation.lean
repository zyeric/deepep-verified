import ForwarderBatchProgress
import CoordinatorPass

namespace N9.CoordinatorWindow
open N9.ForwarderBatch Projected

/-- Count only decisions taken. Inspection at the route branch has debited
the remaining count but has not yet changed the NVL tail. -/
def decided (s : State) : Source → Nat :=
  match s.phase with
  | .loop b | .route b => setSource s.rdmaHead b.source b.ordinal
  | .waitCopy b => setSource s.rdmaHead b.source (b.ordinal+1)
  | _ => s.rdmaHead

def hits (cfg : Inputs) (col : Source) : Nat → Nat
  | 0 => 0
  | i+1 => hits cfg col i + (cfg.routed col i).toNat

def selected (cfg : Inputs) (heads : Source → Nat) : Nat :=
  hits cfg 0 (heads 0) + hits cfg 1 (heads 1)

theorem selectionStep (cfg : Inputs) (heads : Source → Nat) (src : Source) (i : Nat) :
    selected cfg (setSource heads src (i+1)) =
      selected cfg (setSource heads src i) + (cfg.routed src i).toNat := by
  have cases : src = 0 ∨ src = 1 := by decide +revert
  rcases cases with rfl | rfl <;> simp [selected,setSource,hits] <;> omega

private theorem conserveStep {cfg : Inputs} {s t : State} {event : Event}
    (step : Step cfg s event t) (inv : Invariant cfg s)
    (balanced : s.nvlTail = selected cfg (decided s)) :
    t.nvlTail = selected cfg (decided t) := by
  cases step with
  | outer phase _ | readNvlHead phase _ _ | room phase _ | publish phase | retire phase _ =>
    simpa [decided,phase] using balanced
  | @poll sample phase _ =>
    have same : setSource s.rdmaHead s.candidate (s.rdmaHead s.candidate) = s.rdmaHead := by
      funext i
      simp [setSource]; rintro rfl; rfl
    by_cases h : s.pollReady sample <;> simpa [decided,phase,State.polled,h,same] using balanced
  | inspect phase _ => simpa [decided,phase,State.inspected] using balanced
  | skip phase miss => simpa [decided,phase,Batch.next,selectionStep,miss] using balanced
  | copy phase hit =>
    simp [State.selected,Batch.select,decided,selectionStep,hit]
    simpa [decided,phase] using balanced
  | waited phase => simpa [decided,phase,Batch.next] using balanced
  | @report b phase done =>
    have bnd : BatchBounds s b 0 := by simpa [State.batchBounds,phase] using inv.bounds
    have atEnd : b.ordinal = b.limit := by have := bnd.cursor; omega
    simpa [decided,phase,State.reported,atEnd] using balanced

theorem routeConservation {cfg : Inputs} {s : State} (run : Reached cfg s) :
    s.nvlTail = selected cfg (decided s) := by
  induction run with
  | initial => rfl
  | step prior e ih =>
    obtain ⟨event,fired⟩ := e
    exact conserveStep fired (reached_invariant prior) ih

/-- Effective inputs for the two active forwarder CTAs. -/
def inputs (d : Fin 2) (r : Reader) := fixture (activeOwner d r)

theorem geometry (d : Fin 2) (r : Reader) (src : Source) :
    (inputs d r).total src = 8 ∧ (inputs d r).rdmaCapacity = 4 ∧
    (inputs d r).nvlChunk = 2 ∧ (inputs d r).nvlCapacity = 4 := by decide +revert

theorem formed (d : Fin 2) (r : Reader) : (inputs d r).wellFormed := by
  unfold Inputs.wellFormed
  simp only [PrefixWords.ready,PrefixWords.remaining]
  decide +revert

def rows (r : Reader) : Nat := if r = 0 ∨ r = 7 then 12 else 0

set_option maxHeartbeats 2000000 in
theorem routedTotals (d : Fin 2) (r : Reader) :
    selected (inputs d r) (fun _ => 8) = rows r := by decide +revert

theorem retiredTail {d : Fin 2} {r : Reader} {s : State} {frames : List Frame}
    (run : Run (inputs d r) s frames) (ended : s.phase = .retired) :
    s.nvlPublished = rows r ∧ ∀ src, s.reportValue src = 8 := by
  obtain ⟨_,before,prior,_,_,records⟩ := retirement_cut run (formed d r) ended
  have inv := reached_invariant run.reachable
  have reports (src) := (records src).2.2.2.trans (geometry d r src).1
  have head : s.rdmaHead = fun _ => 8 := by
    funext src
    have h := reports src
    rw [State.reportValue,inv.stores] at h
    split at h
    · contradiction
    · exact h
  have eq : s.nvlTail = s.nvlPublished := by
    simpa [ended] using (reached_nvl_bounds run.reachable (formed d r).2.1).2
  refine ⟨?_,reports⟩
  rw [← eq,routeConservation run.reachable,decided,ended]
  simpa [head] using routedTotals d r

#assert_proof_axioms routeConservation
#assert_proof_axioms retiredTail
end N9.CoordinatorWindow
