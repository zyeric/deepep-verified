import ODJointPoll
import ODHeadFree
import ODMissRecurring

/-! The watched request need only be granted on a persistent suffix.
Each positive publication needs a separate quota only when revisited
arbitrarily late while current. The supplied graph pays for seed reads. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Crew.JointPoll
open CommVerify.EventGraph (Execution)
open Q1.Progress
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat} {d : Dispatch}

def Supply (v : Pair.Trace B) (X : Execution Pulse.Node Nat) (d : Dispatch) : Prop :=
  (Poll.Whole.Matches v X ∧ Poll.Whole.LocalEdges v X) ∧
    Head.PersistentAsk v d ∧ Poll.Misses.RecurringQuota v

theorem supplyIff (issue : Head.Issue v d) :
    Supply v X d ↔ Poll.Stream v X ∧ Watch.Ticks v ∧ Poll.RetireSources v X := by
  constructor
  · rintro ⟨graph,ask,quota⟩
    have log := Poll.Whole.streamIffNeighbors.mpr graph
    exact ⟨log,Head.ticks issue ask,(Poll.Misses.quota_retire log).mp quota⟩
  rintro ⟨log,ticks,retired⟩
  exact ⟨Poll.Whole.streamIffNeighbors.mp log,
    Head.discharged (Watch.exactTicks.mpr ticks) d,(Poll.Misses.quota_retire log).mpr retired⟩

/-- No ownership of hits is needed in this direction. -/
theorem supplyOfFields (all : Fields v X d) : Supply v X d := by
  have log := Poll.Whole.streamIffNeighbors.mpr all.1
  exact ⟨all.1,Head.fromRegrant all.2.1,
    (Poll.Misses.quota_retire log).mpr ((Poll.Misses.fixed_retire log).mp all.2.2)⟩

theorem supplyAt (steps : Follows v d) : Supply v X d ↔ Fields v X d :=
  (supplyIff (Head.issued (Demand.issues steps))).trans (exactFields steps).symm

/-- Tick service and source retirement on v are established before
quantifying over any re-encoding of that trace by other dispatches. -/
theorem fixedSupply (issue : Head.Issue v d) (all : Supply v X d) :
    ∃ b : Nat, Poll.Misses.build v.origin b v.offer = v ∧ Poll.Misses.Accepts v b ∧
      (∀ a : Dispatch, Head.PersistentAsk v a) ∧
      ∀ e : Dispatch, Follows v e → Demand.Once v e ∧
        ∀ G : Execution Pulse.Node Nat, (Fields v G e ↔ Poll.Stream v G) ∧
          (Supply v G e ↔ Poll.Stream v G) := by
  obtain ⟨log,ticks,retired⟩ := (supplyIff issue).mp all
  obtain ⟨b,same⟩ := (Poll.Misses.fixed_retire log).mpr retired
  refine ⟨b,same,(Poll.Misses.fixed_run v b).mp same,Head.discharged (Watch.exactTicks.mpr ticks),?_⟩
  intro e steps
  have grant := (Demand.iffTicks steps).mpr ticks
  refine ⟨(Demand.iffOnce steps).mp grant,?_⟩
  intro G
  have eq : Fields v G e ↔ Poll.Stream v G :=
    ⟨fun f => Poll.Whole.streamIffNeighbors.mpr f.1,
     fun good => ⟨Poll.Whole.streamIffNeighbors.mp good,grant,b,same⟩⟩
  exact ⟨eq,(supplyAt steps).trans eq⟩

/-- One universal bound for all dispatches is obtained even when the
given dispatch is known to implement only the watched requests. -/
theorem replaceAt {e : Dispatch} (issue : Head.Issue v d) (all : Supply v X d)
    (steps : Follows v e) : Fields v X e ∧ Demand.Once v e := by
  obtain ⟨_,_,_,_,later⟩ := fixedSupply issue all
  obtain ⟨once,eq⟩ := later e steps
  exact ⟨(eq X).1.mpr (Poll.Whole.streamIffNeighbors.mpr all.1),once⟩

#assert_proof_axioms supplyIff
#assert_proof_axioms supplyOfFields
#assert_proof_axioms supplyAt
#assert_proof_axioms fixedSupply
#assert_proof_axioms replaceAt
end Q1.OccurrenceDelivery.SourceCall.Retry.Crew.JointPoll
