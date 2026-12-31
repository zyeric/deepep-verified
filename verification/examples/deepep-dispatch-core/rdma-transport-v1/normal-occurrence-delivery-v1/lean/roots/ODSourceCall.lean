import ODCommonCall
import ODLayoutSource

/-! The layout provider consumes original input words and the actual
    mask generation rule. None of the receive facts are parameters. -/
namespace Q1.OccurrenceDelivery.SourceCall
open CommVerify.EventGraph (Execution)
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat} {total : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Q1.Progress.Output.Evening.Fits B d)

theorem generatedTrace (src : LayoutSource.Generated u total)
    (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X)
    (service : Transit.Scheduled v) (front : ∃ g, Poll.Frontier v X g)
    (votes : ∀ n, Ballot.Covered v n) : Result u fit v X := by
  obtain ⟨mask,small,part⟩ := LayoutSource.route src
  exact selectTrace u fit cold log service front votes mask small part

theorem generatedIff (src : LayoutSource.Generated u total)
    (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X) :
    Result u fit v X ↔
      Transit.Scheduled v ∧ (∃ g, Poll.Frontier v X g) ∧ ∀ n, Ballot.Covered v n :=
  ⟨necessary u fit cold log,
    fun p => generatedTrace u fit src cold log p.1 p.2.1 p.2.2⟩

#assert_proof_axioms generatedTrace
#assert_proof_axioms generatedIff
end Q1.OccurrenceDelivery.SourceCall

namespace Q1.OccurrenceDelivery.SourceCall
open CommVerify.EventGraph (Execution)
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

/-- In this specialization the masks and intervals are computed before
    taking the trace. Its launch is indexed by the resulting layout. -/
theorem fromIDs {B : Launch} (u : DLayout.SharedInput B) (total : Nat)
    (positive : 0 < total) (divisible : total % 16 = 0) (cap : total / 16 ≤ 1024)
    (range : ∀ s t, t < B.length s → ∀ k : Pos, u.data s t (1544+k.val) ≠ invalid →
      u.data s t (1544+k.val) < total)
    {v : Pair.Trace (LayoutSource.launch u total)} {X : Execution Pulse.Node Nat}
    (fit : ∀ d, Q1.Progress.Output.Evening.Fits (LayoutSource.launch u total) d)
    (cold : v.state 0 = Pair.initial (LayoutSource.launch u total)) (log : Poll.Stream v X)
    (service : Transit.Scheduled v) (front : ∃ g, Poll.Frontier v X g)
    (votes : ∀ n, Ballot.Covered v n) :
    Result (LayoutSource.supplied u total) fit v X :=
  generatedTrace _ fit (LayoutSource.generated u positive divisible cap range)
    cold log service front votes

#assert_proof_axioms fromIDs
end Q1.OccurrenceDelivery.SourceCall
