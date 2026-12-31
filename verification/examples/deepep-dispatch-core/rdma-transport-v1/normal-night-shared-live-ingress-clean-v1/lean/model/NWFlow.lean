import NWFollow

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
open Definite (CertifiedIssue allRequests Stops)
set_option maxRecDepth 65536
set_option maxHeartbeats 4300000
variable {B : Launch} {v : Pair.Trace B} {m n i j : Nat}
    {p : Posting v} {X : Execution Pulse.Node Nat}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)

def WithIssued (X : Execution Pulse.Node Nat) (v : Pair.Trace B) (m : Nat) :=
  ∃ call : Established u fit v m,
    let h := call.history.1.progress.readings m
    let first := call.history.1.progress.first
    let z := W2.Rise.model u fit h first.1
    ∀ p : Posting v, ∃ H Y, Definite.Observations u fit h first.1 p H Y ∧
      OriginalReads z p H Y ∧ Connected X z p H Y ∧
      (∀ J Z, BasisGraph z p J Z → H = J ∧ Y = Z) ∧
      CertifiedIssue u fit h first.1 p H Y (Poll.part v X m) ∧
      RoutedReads u fit h first.1 p H Y X

theorem sameCall (s : Poll.Stream v X) :
    WithIssued u fit X v m ↔ WithPolling u fit X v m := by
  constructor
  · rintro ⟨call,all⟩
    refine ⟨call,?_⟩
    intro h first z p
    obtain ⟨H,Y,obs,raw,connected,unique,_⟩ := all p
    exact ⟨H,Y,obs,raw,connected,unique⟩
  rintro ⟨call,all⟩
  refine ⟨call,?_⟩
  intro h first z p
  obtain ⟨H,Y,obs,raw,connected,unique⟩ := all p
  have cert := Definite.certifyIssue u fit h first.1 obs.call.result (s.tape m)
  exact ⟨H,Y,obs,raw,connected,unique,cert,routedReads u fit h first.1 s raw cert⟩

theorem endToEndFromPoll (cold : v.state 0 = Pair.initial B) (s : Poll.Stream v X) :
    (Transit.Scheduled v ∧ (∃ f, Poll.Frontier v X f) ∧ ∀ n, Ballot.Covered v n) ↔
      ∃ m, WithIssued u fit X v m ∧ ∀ j, WithIssued u fit X v j → j = m := by
  constructor
  · rintro ⟨services,⟨_,g⟩,votes⟩
    obtain ⟨m,hit,only⟩ := endToEndPolling u fit cold services s g votes
    exact ⟨m,(sameCall u fit s).mpr hit,fun j call => only j ((sameCall u fit s).mp call)⟩
  rintro ⟨m,call,_⟩
  exact (pollingCriterion u fit cold s).mpr ⟨m,(sameCall u fit s).mp call⟩

#assert_proof_axioms sameCall
#assert_proof_axioms endToEndFromPoll
#print axioms endToEndFromPoll
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
