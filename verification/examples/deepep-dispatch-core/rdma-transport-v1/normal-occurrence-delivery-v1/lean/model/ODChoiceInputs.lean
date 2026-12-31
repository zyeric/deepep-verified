import MNEnd
import LWChoices

namespace Q1.OccurrenceDelivery.SourceCall.Choices
open CommVerify.EventGraph (Execution)
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open Q1.Progress.Evening (AtRead)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat} {total : Nat}

structure Conditions (v : Pair.Trace B) : Prop where
  scheduled : RetryService v
  settled : SettledSamples v
  checked : Accepted B v.offer

theorem inputs (cold : v.state 0 = Pair.initial B) : Conditions v ↔ Inputs v := by
  rw [inputs_iff cold]
  constructor
  · intro c
    exact ⟨(Transit.services cold).mpr c.scheduled,c.settled,(accepted_iff cold).mp c.checked⟩
  · rintro ⟨service,settled,legal⟩
    exact ⟨(Transit.services cold).mp service,settled,(accepted_iff cold).mpr legal⟩

theorem bookOfAccepted (cold : v.state 0 = Pair.initial B) (ok : Accepted B v.offer) :
    Poll.Stream v (Poll.book v) := by
  have legal := (accepted_iff cold).mp ok
  have prefixes := (prefixes_iff cold).mp legal
  exact Poll.bookStream (fun n => (prefixes n).words)

theorem bookOf (cold : v.state 0 = Pair.initial B) (ok : Conditions v) :
    Poll.Stream v (Poll.book v) :=
  bookOfAccepted cold ok.checked

/-- On real polling reads the supplied stream and the book name the
same version. No identification of either full reference is made. -/
theorem sameVersion (cold : v.state 0 = Pair.initial B) (ok : Conditions v)
    (log : Poll.Stream v X) {c : D} {w : Word} {i : Nat} {l : L}
    (read : AtRead (v.channel c) i w l) :
    X.readsFrom (.get c w i l) = (Poll.book v).readsFrom (.get c w i l) :=
  (log.sameVersion read).trans ((bookOf cold ok).sameVersion read).symm

#assert_proof_axioms Conditions
#assert_proof_axioms inputs
#assert_proof_axioms bookOfAccepted
#assert_proof_axioms bookOf
#assert_proof_axioms sameVersion
end Q1.OccurrenceDelivery.SourceCall.Choices
