import ODChoiceInputs

namespace Q1.OccurrenceDelivery.SourceCall.Choices.FirstCut

open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open Q1.Progress.Evening (Provider)

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}

/-- The service and sampling conditions locate the first finish on the
    supplied trace before any input monitor certificate is needed. -/
theorem firstOfLiveness (cold : v.state 0 = Pair.initial B)
    (service : RetryService v) (settled : SettledSamples v) :
    ∃ m, Q1.Progress.Output.Dispatch.First v m := by
  have fair := (rawFair_iff v).mpr ⟨service,settled⟩
  obtain ⟨_,done⟩ := v.actualFinish cold fair
  exact Q1.Progress.Output.Dispatch.earliest done

/-- The existing strict check on the original choices strictly before m. -/
def EndCheck (v : Pair.Trace B) (m : Nat) : Prop :=
  (Q1.Progress.Evening.Monitor.AllWords.atTime v m).strict = none

theorem endCheck_iff_provider (cold : v.state 0 = Pair.initial B) :
    EndCheck v m ↔ Provider v m :=
  Q1.Progress.Evening.Monitor.AllWords.provider_iff cold m

/-- A clean prefix at an independently verified terminal cut supplies
    all three execution conditions for the same trace. -/
theorem conditionsOfEndCheck (cold : v.state 0 = Pair.initial B)
    (done : v.Finished m) (pass : EndCheck v m) : Conditions v := by
  have ready := (endCheck_iff_provider cold).mp pass
  obtain ⟨fair,legal⟩ := (terminal_iff cold).mpr ⟨m,done,ready⟩
  obtain ⟨service,settled⟩ := (rawFair_iff v).mp fair
  exact ⟨service,settled,(accepted_iff cold).mpr legal⟩

theorem acceptedIffFirstCheck (cold : v.state 0 = Pair.initial B) (first : Q1.Progress.Output.Dispatch.First v m) :
    Accepted B v.offer ↔ EndCheck v m := by
  constructor
  · intro checked
    exact checked m
  · intro pass
    exact (conditionsOfEndCheck cold first.1 pass).checked

theorem conditionsIffFirstCheck (cold : v.state 0 = Pair.initial B) :
    Conditions v ↔ ∃ m, Q1.Progress.Output.Dispatch.First v m ∧ EndCheck v m := by
  constructor
  · intro ok
    obtain ⟨m,first⟩ := firstOfLiveness cold ok.scheduled ok.settled
    exact ⟨m,first,(acceptedIffFirstCheck cold first).mp ok.checked⟩
  · rintro ⟨_,first,pass⟩
    exact conditionsOfEndCheck cold first.1 pass

#assert_proof_axioms firstOfLiveness
#assert_proof_axioms endCheck_iff_provider
#assert_proof_axioms conditionsOfEndCheck
#assert_proof_axioms acceptedIffFirstCheck
#assert_proof_axioms conditionsIffFirstCheck
end Q1.OccurrenceDelivery.SourceCall.Choices.FirstCut
