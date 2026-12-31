import NWClosed

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 3400000
variable {B : Launch} {v : Pair.Trace B} {m : Nat}

variable (input : DLayout.SharedInput B) (size : ∀ d, Output.Evening.Fits B d)

structure IssuedCall (v : Pair.Trace B) (m : Nat) : Prop extends SolvedCall input size v m where
  logs : ∃ X, Poll.Tape v m X
  issued :
    let h := history.1.progress.readings m
    let first := history.1.progress.first
    let z := W2.Rise.model input size h first.1
    ∀ p : Posting v, ∃ H Y, Definite.Observations input size h first.1 p H Y ∧
      (∀ J Z, BasisGraph z p J Z → H = J ∧ Y = Z) ∧
      ∀ X, Poll.Tape v m X → Definite.CertifiedIssue input size h first.1 p H Y X

theorem issueOf (call : SolvedCall input size v m) : IssuedCall input size v m := by
  refine ⟨call,⟨_,Poll.serialTape (call.history.1.progress.readings m).words⟩,?_⟩
  intro h first z p
  obtain ⟨H,Y,cert,only⟩ := call.observable p
  exact ⟨H,Y,cert,only,fun _ log => Definite.certifyIssue input size h first.1 cert.call.result log⟩

theorem issued_iff : IssuedCall input size v m ↔ Outcome input size v m :=
  ⟨fun call => (solved_iff input size).mp call.toSolvedCall,
    fun outcome => issueOf input size ((solved_iff input size).mpr outcome)⟩

theorem endToEndIssued : CallResult input (IssuedCall input) :=
  withEvidence input (IssuedCall input) (fun cap _ _ => issued_iff input cap)

#assert_proof_axioms issueOf
#assert_proof_axioms issued_iff
#assert_proof_axioms endToEndIssued
#print axioms endToEndIssued
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
