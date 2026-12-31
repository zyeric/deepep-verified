import ODJointSupply
import ODIssuedAccepted
import ODRetireSources
import ODAtFinishTest

/-! The direct finish implication is separated from recovery. The only
reference to a given run is v. Every graph change below needs Stream
on that graph and every dispatch change needs Follows on that trace. -/
namespace Q1.OccurrenceDelivery.SourceCall.Choices
open CommVerify.EventGraph (Execution)
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open Retry.Crew
open ClockMachine.Sweep.Issued (Guarded Raw Low acceptedIffRaw acceptedIffLow)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
    {d : Retry.Crew.Dispatch}

def RawInput (v : Pair.Trace B) (X : Execution Pulse.Node Nat) (d : Retry.Crew.Dispatch) : Prop :=
  JointPoll.Supply v X d ∧ Guarded v d (Raw v)

def LowInput (v : Pair.Trace B) (X : Execution Pulse.Node Nat) (d : Retry.Crew.Dispatch) : Prop :=
  JointPoll.Supply v X d ∧ Guarded v d (Low X)

theorem supplySufficient (cold : v.state 0 = Pair.initial B) (issue : Head.Issue v d)
    (sources : JointPoll.Supply v X d)
    (last : ∀ c dst i, MissingOffer (v.channel c) dst i) : FinishTest v X := by
  obtain ⟨log,ticks,retired⟩ := (JointPoll.supplyIff issue).mp sources
  exact (finishTest_iff cold).mpr ⟨log,⟨Retry.Watch.exactTicks.mpr ticks,
    (Poll.retireSources_iff log).mp retired,(accepted_iff_missing cold log).mpr last⟩⟩

theorem supplyNecessary (cold : v.state 0 = Pair.initial B) (pass : FinishTest v X)
    (a : Retry.Crew.Dispatch) :
    JointPoll.Supply v X a ∧ ∀ c dst i, MissingOffer (v.channel c) dst i := by
  obtain ⟨log,ok⟩ := (finishTest_iff cold).mp pass
  exact ⟨⟨Poll.Whole.streamIffNeighbors.mp log,Head.discharged ok.scheduled a,
    (Poll.Misses.quota_retire log).mpr ((Poll.retireSources_iff log).mpr ok.settled)⟩,
    (accepted_iff_missing cold log).mp ok.checked⟩

theorem rawSufficient (cold : v.state 0 = Pair.initial B) (steps : Follows v d)
    (input : RawInput v X d) : FinishTest v X := by
  have log := Poll.Whole.streamIffNeighbors.mpr input.1.1
  have accepted := (acceptedIffRaw cold steps log).mpr input.2
  exact supplySufficient cold (Head.issued (Demand.issues steps)) input.1
    ((accepted_iff_missing cold log).mp accepted)

theorem lowSufficient (cold : v.state 0 = Pair.initial B) (steps : Follows v d)
    (input : LowInput v X d) : FinishTest v X := by
  have log := Poll.Whole.streamIffNeighbors.mpr input.1.1
  have accepted := (acceptedIffLow cold steps log).mpr input.2
  exact supplySufficient cold (Head.issued (Demand.issues steps)) input.1
    ((accepted_iff_missing cold log).mp accepted)

theorem issuedNecessary (cold : v.state 0 = Pair.initial B) (steps : Follows v d)
    (pass : FinishTest v X) : RawInput v X d ∧ LowInput v X d := by
  obtain ⟨sources,last⟩ := supplyNecessary cold pass d
  have log := Poll.Whole.streamIffNeighbors.mpr sources.1
  have accepted := (accepted_iff_missing cold log).mpr last
  exact ⟨⟨sources,(acceptedIffRaw cold steps log).mp accepted⟩,
    ⟨sources,(acceptedIffLow cold steps log).mp accepted⟩⟩

theorem rawIff (cold : v.state 0 = Pair.initial B) (steps : Follows v d) :
    FinishTest v X ↔ RawInput v X d :=
  ⟨fun pass => (issuedNecessary cold steps pass).1,rawSufficient cold steps⟩

theorem lowIff (cold : v.state 0 = Pair.initial B) (steps : Follows v d) :
    FinishTest v X ↔ LowInput v X d :=
  ⟨fun pass => (issuedNecessary cold steps pass).2,lowSufficient cold steps⟩

/-- The same b and same raw history carry every later call. A new G has
to explain the loads of that history before it can be used. -/
theorem issuedBudget (cold : v.state 0 = Pair.initial B) (steps : Follows v d)
    (input : RawInput v X d) :
    ∃ b : Nat, Poll.Misses.build v.origin b v.offer = v ∧ Poll.Misses.Accepts v b ∧
      ∀ e : Retry.Crew.Dispatch, Follows v e → Demand.Once v e ∧
        ∀ G : Execution Pulse.Node Nat,
          (FinishTest v G ↔ Poll.Stream v G) ∧ (RawInput v G e ↔ Poll.Stream v G) ∧
          (LowInput v G e ↔ Poll.Stream v G) := by
  have old := Poll.Whole.streamIffNeighbors.mpr input.1.1
  have accepted := (acceptedIffRaw cold steps old).mpr input.2
  obtain ⟨b,same,paid,_,later⟩ :=
    JointPoll.fixedSupply (Head.issued (Demand.issues steps)) input.1
  refine ⟨b,same,paid,?_⟩
  intro e issue
  obtain ⟨once,good⟩ := later e issue
  refine ⟨once,?_⟩
  intro G
  have raw : RawInput v G e ↔ Poll.Stream v G :=
    ⟨fun x => (good G).2.mp x.1,fun log =>
      ⟨(good G).2.mpr log,(acceptedIffRaw cold issue log).mp accepted⟩⟩
  have low : LowInput v G e ↔ Poll.Stream v G :=
    ⟨fun x => (good G).2.mp x.1,fun log =>
      ⟨(good G).2.mpr log,(acceptedIffLow cold issue log).mp accepted⟩⟩
  exact ⟨(rawIff cold issue).trans raw,raw,low⟩

#assert_proof_axioms supplySufficient
#assert_proof_axioms supplyNecessary
#assert_proof_axioms rawSufficient
#assert_proof_axioms lowSufficient
#assert_proof_axioms issuedNecessary
#assert_proof_axioms rawIff
#assert_proof_axioms lowIff
#assert_proof_axioms issuedBudget
end Q1.OccurrenceDelivery.SourceCall.Choices
