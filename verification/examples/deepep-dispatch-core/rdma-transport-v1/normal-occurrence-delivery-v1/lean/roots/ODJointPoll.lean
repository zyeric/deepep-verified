import NWNeighborIff
import ODDemandExact
import ODMissMachineRun

/-! A fixed trace, with a supplied event graph and a supplied worker
dispatch. The bound witnesses exact reproduction, including raw offers.
No condition here substitutes for final scan agreement. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Crew.JointPoll

open CommVerify.EventGraph (Execution)
open Q1.Progress
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
  {d : Dispatch}

def Fields (v : Pair.Trace B) (X : Execution Pulse.Node Nat) (d : Dispatch) : Prop :=
  (Poll.Whole.Matches v X ∧ Poll.Whole.LocalEdges v X) ∧
  Demand.Regrant v d ∧ ∃ b : Nat, Poll.Misses.build v.origin b v.offer = v

theorem exactFields (steps : Follows v d) :
    Fields v X d ↔ Poll.Stream v X ∧ Watch.Ticks v ∧ Poll.RetireSources v X := by
  constructor
  · rintro ⟨graph,grant,repro⟩
    have log := Poll.Whole.streamIffNeighbors.mpr graph
    exact ⟨log,(Demand.iffTicks steps).mp grant,(Poll.Misses.fixed_retire log).mp repro⟩
  rintro ⟨log,tick,retired⟩
  exact ⟨Poll.Whole.streamIffNeighbors.mp log,(Demand.iffTicks steps).mpr tick,
    (Poll.Misses.fixed_retire log).mpr retired⟩

theorem countFields (steps : Follows v d) :
    Fields v X d ↔ (Poll.Whole.Matches v X ∧ Poll.Whole.LocalEdges v X) ∧
      Demand.Once v d ∧ Poll.Misses.Bounded v := by
  constructor
  · intro h
    obtain ⟨log,_,retired⟩ := (exactFields steps).mp h
    exact ⟨h.1,(Demand.iffOnce steps).mp h.2.1,(Poll.Misses.retire_iff log).mp retired⟩
  rintro ⟨graph,once,bd⟩
  have log := Poll.Whole.streamIffNeighbors.mpr graph
  exact ⟨graph,(Demand.iffOnce steps).mpr once,
    (Poll.Misses.fixed_retire log).mpr ((Poll.Misses.retire_iff log).mpr bd)⟩

theorem consequences (steps : Follows v d) (h : Fields v X d) :
    Turns v (Watch.counter v) ∧ Poll.RetireSources v X ∧ Poll.Arrivals v X ∧
      Poll.OneAck v X ∧ Poll.Refresh v X := by
  have log := Poll.Whole.streamIffNeighbors.mpr h.1
  exact ⟨(Demand.iffTurns steps).mp h.2.1,
    Poll.Misses.service log ((countFields steps).mp h).2.2⟩

theorem fixedBudget (steps : Follows v d) (h : Fields v X d) :
    ∃ b : Nat, Poll.Misses.build v.origin b v.offer = v ∧
      Poll.Misses.Accepts v b ∧
      ∀ e : Dispatch, Follows v e → Demand.Once v e ∧
        ∀ G : Execution Pulse.Node Nat, Fields v G e ↔ Poll.Stream v G := by
  obtain ⟨b,repro⟩ := h.2.2
  refine ⟨b,repro,(Poll.Misses.fixed_run v b).mp repro,?_⟩
  intro e issue
  have grant := (Demand.iffTicks issue).mpr ((Demand.iffTicks steps).mp h.2.1)
  refine ⟨(Demand.iffOnce issue).mp grant,?_⟩
  intro G
  exact ⟨fun good => Poll.Whole.streamIffNeighbors.mpr good.1,
    fun log => ⟨Poll.Whole.streamIffNeighbors.mp log,grant,b,repro⟩⟩

#assert_proof_axioms exactFields
#assert_proof_axioms countFields
#assert_proof_axioms consequences
#assert_proof_axioms fixedBudget
end Q1.OccurrenceDelivery.SourceCall.Retry.Crew.JointPoll
