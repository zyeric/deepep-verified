import NWLog

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll

open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Backed)
open Pulse (Node Reads number source)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat} {m : Nat}

/-- Word history and the actual RF on effective reads determine the value
agreement with the native records, on the caller's consistent cut. -/
theorem tapeOfBackedBookRF (history : Backed v m)
    (ok : Consistent (issuer v m) (part v X m))
    (rf : ∀ r, Reads v m r → X.readsFrom r = (book v).readsFrom r) :
    Tape v m (part v X m) := by
  refine ⟨ok, ?_⟩
  intro r read
  have rd : (issuer v m).access r = .read := Pulse.rd.mpr read
  have value := ok.valueAgreement rd
  change X.readValue r = number v (X.readsFrom r) at value
  have pick : X.readsFrom r = source v r := rf r read
  rw [pick] at value
  exact value.trans (Pulse.backed history read).2.2.1.symm

/-- No equality test at an inactive node is used in either direction. -/
theorem tapeIffConsistentBookRF (history : Backed v m) :
    Tape v m (part v X m) ↔
      Consistent (issuer v m) (part v X m) ∧
        ∀ r, Reads v m r → X.readsFrom r = (book v).readsFrom r := by
  constructor
  · intro tape
    refine ⟨tape.valid, ?_⟩
    intro r read
    exact (tape.synchronizes read).1
  · rintro ⟨ok, rf⟩
    exact tapeOfBackedBookRF history ok rf

#assert_proof_axioms tapeOfBackedBookRF
#assert_proof_axioms tapeIffConsistentBookRF

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
