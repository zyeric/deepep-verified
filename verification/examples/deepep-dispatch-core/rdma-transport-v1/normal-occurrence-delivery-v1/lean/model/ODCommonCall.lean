import ODTrack
import ODCallResult

namespace Q1.OccurrenceDelivery.SourceCall
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting)
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open Model (batch layout UniqueOwners)
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Q1.Progress.Output.Evening.Fits B d)

theorem selectTrace (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X)
    (service : Transit.Scheduled v) (front : ∃ g, Poll.Frontier v X g)
    (votes : ∀ n, Ballot.Covered v n) (mask : u.Routed) (small : Fits (layout u))
    (part : UniqueOwners (batch u) (layout u)) : Result u fit v X := by
  obtain ⟨m,only,call,posts⟩ := originalTrace u fit cold log service front votes mask small part
  refine ⟨m,only,call,?_⟩
  intro live stop q
  obtain ⟨H,Y,Z,post,proof⟩ := posts q
  refine ⟨H,Y,Z,post,track u fit live stop cold post mask small part,?_⟩
  intro k bound
  exact ⟨post.delivered k bound,(proof k bound).2.2.2.2.2.2⟩

/-- On the fixed trace and supplied polling stream all three execution
    requirements are necessary for this result. The proof uses the
    chosen call and its references, never a converse of list delivery. -/
theorem necessary (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X)
    (one : Result u fit v X) :
    Transit.Scheduled v ∧ (∃ g, Poll.Frontier v X g) ∧ ∀ n, Ballot.Covered v n := by
  obtain ⟨m,only,call,posts⟩ := one
  apply (usingStream u fit cold log).mpr
  refine ⟨m,⟨call,?_⟩,only⟩
  intro _ _ q
  obtain ⟨H,Y,Z,post,_⟩ := posts q
  exact ⟨H,Y,Z,post.compatible⟩

#assert_proof_axioms selectTrace
#assert_proof_axioms necessary
end
end Q1.OccurrenceDelivery.SourceCall
