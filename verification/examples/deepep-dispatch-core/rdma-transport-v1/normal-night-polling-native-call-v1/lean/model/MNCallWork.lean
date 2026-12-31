import MNFrontCommon
import MNReads
import EVCopies

/-! Service at instruction sites, both directions of the FIFO, and
both copy engines remain external. No progress conclusion, deadline,
provider, finishing time or all-read agreement is supplied. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
set_option maxRecDepth 65536
set_option maxHeartbeats 4600000
variable {B : Launch} {v : Pair.Trace B}

structure Inputs (v : Pair.Trace B) : Prop where
  service : Transit.Scheduled v
  propagation : Propagation.LocalPropagation v
  writes : ∀ n, Writes.Prior v n
  scans : ∀ n, Ballot.Covered v n

theorem Inputs.reads (h : Inputs v) (cold : v.state 0 = Pair.initial B) : ReadsLegal v :=
  (reads_iff cold).mpr fun n => ⟨h.writes n,h.scans n⟩

theorem inputs_iff (cold : v.state 0 = Pair.initial B) :
    Inputs v ↔ Transit.Scheduled v ∧ SettledSamples v ∧ ReadsLegal v := by
  constructor
  · exact fun h => ⟨h.service,h.propagation.settled,h.reads cold⟩
  rintro ⟨schedule,settled,known⟩
  have records := (reads_iff cold).mp known
  have native (n) := (records n).1
  have stores (n) := (Writes.prior_iff cold).mp (native n)
  exact ⟨schedule,(Propagation.local_iff cold stores).mpr settled,native,fun n => (records n).2⟩

/-- The common-cut route subsumes the independent read-source check,
since it reports an actual strict writer for every original read. -/
theorem commonInputs_iff (cold : v.state 0 = Pair.initial B) :
    Inputs v ↔ Transit.Scheduled v ∧ Propagation.Common v ∧ ∀ n, Ballot.Covered v n := by
  constructor
  · intro h
    exact ⟨h.service,Propagation.commonOf cold
      (fun n => (Writes.prior_iff cold).mp (h.writes n)) h.propagation.settled,h.scans⟩
  rintro ⟨work,common,scans⟩
  have source := ((Propagation.common_iff cold).mp common).2
  exact ⟨work,common.localPropagation,fun n => (Writes.prior_iff cold).mpr (source n),scans⟩

/-- Sufficient, stronger implementation rule: give each row probe a
constant retirement window. This is deliberately absent from Inputs. -/
theorem inputsOfUniform (cold : v.state 0 = Pair.initial B) (service : Transit.Scheduled v)
    (propagation : Propagation.LocalPropagation v) (prior : ∀ n, Writes.Prior v n)
    (uniform : ScanVoteWindow v) : Inputs v :=
  ⟨service,propagation,prior,Ballot.coverOfAgreement cold
    (ownerAgreementOfCoherence (coherenceOfEpoch (epochOfWindow uniform)))⟩

theorem inputsOfProgress {m : Nat} (g : ProgressTo v m) : Inputs v := by
  have cold := (g.readings 0).cold
  exact (inputs_iff cold).mpr ⟨(Transit.services cold).mpr g.service,g.settling,
    (prefixes_iff cold).mpr g.readings⟩

#assert_proof_axioms Inputs.reads
#assert_proof_axioms inputs_iff
#assert_proof_axioms commonInputs_iff
#assert_proof_axioms inputsOfUniform
#assert_proof_axioms inputsOfProgress
#print axioms inputs_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
