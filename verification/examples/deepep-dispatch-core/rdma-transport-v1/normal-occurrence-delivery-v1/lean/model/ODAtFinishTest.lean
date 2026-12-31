import ODAtTensor
import ODChoiceFirst
import NWLogBookRF
import NWAfterTape
import DSilent

namespace Q1.OccurrenceDelivery.SourceCall

open CommVerify.EventGraph (Execution)
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open _root_.W2.Stream (Posting)

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}

/-- The monitor and tape use the first finish of the supplied trace. -/
def FinishTest (v : Pair.Trace B) (X : Execution Pulse.Node Nat) : Prop :=
  ∃ m, Q1.Progress.Output.Dispatch.First v m ∧
    Choices.FirstCut.EndCheck v m ∧ Poll.Tape v m (Poll.part v X m)

theorem finishTestOfAt (u : DLayout.SharedInput B)
    (fit : ∀ d, Q1.Progress.Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) (out : AtResult u fit v X) : FinishTest v X := by
  obtain ⟨m,_,call,posts⟩ := out
  obtain ⟨_,_,_,post,_⟩ := posts (Posting.now v)
  have progress := call.history.1.progress
  exact ⟨m,progress.first,(Choices.FirstCut.endCheck_iff_provider cold).mpr (progress.readings m),
    post.polling⟩


theorem streamAtFinish {m : Nat} (done : v.Finished m)
    (t : Poll.Tape v m (Poll.part v X m)) : Poll.Stream v X :=
  Poll.streamOfFinishedTape
    (fun sound complete l s => Q1.Progress.Output.Dispatch.Closed.stopped sound complete l s)
    done t

/-- The stream is derived on the original graph. The terminal check supplies
the three remaining conditions, including service and settled samples. -/
theorem finishTest_iff (cold : v.state 0 = Pair.initial B) :
    FinishTest v X ↔ Poll.Stream v X ∧ Choices.Conditions v := by
  constructor
  · rintro ⟨m,first,check,tape⟩
    exact ⟨streamAtFinish first.1 tape,
      Choices.FirstCut.conditionsOfEndCheck cold first.1 check⟩
  · rintro ⟨log,good⟩
    obtain ⟨m,first,pass⟩ := (Choices.FirstCut.conditionsIffFirstCheck cold).mp good
    exact ⟨m,first,pass,log.tape m⟩

/-- On an accepted final history one may compare just the sources on active
reads, retaining the actual graph and its terminal consistency check. -/
theorem finishTest_iff_rf (cold : v.state 0 = Pair.initial B) :
    FinishTest v X ↔ ∃ m, Q1.Progress.Output.Dispatch.First v m ∧
      Choices.FirstCut.EndCheck v m ∧
      CommVerify.EventGraph.Consistent (Poll.issuer v m) (Poll.part v X m) ∧
      ∀ r, Pulse.Reads v m r → X.readsFrom r = (Poll.book v).readsFrom r := by
  constructor
  · rintro ⟨m,first,check,t⟩
    have verified := (Choices.FirstCut.endCheck_iff_provider cold).mp check
    exact ⟨m,first,check,(Poll.tapeIffConsistentBookRF verified.words).mp t⟩
  · rintro ⟨m,first,check,valid,rf⟩
    have verified := (Choices.FirstCut.endCheck_iff_provider cold).mp check
    exact ⟨m,first,check,Poll.tapeOfBackedBookRF verified.words valid rf⟩

/-- Arbitrary routed supply with the original layout bounds and ownership. -/
theorem atFinishTest (u : DLayout.SharedInput B)
    (fit : ∀ d, Q1.Progress.Output.Evening.Fits B d) (cold : v.state 0 = Pair.initial B)
    (mask : u.Routed) (small : Q1.OccurrenceDelivery.Fits (Model.layout u))
    (owners : Model.UniqueOwners (Model.batch u) (Model.layout u)) :
    AtResult u fit v X ↔ FinishTest v X := by
  refine ⟨finishTestOfAt u fit cold, ?_⟩
  intro test
  obtain ⟨log,ok⟩ := (finishTest_iff cold).mp test
  have gates := (Choices.inputs cold).mp ok
  have front := (Poll.frontier_iff v X).mpr
    ((Poll.arrivals_iff log).mpr (visibleOfNoStale ok.settled.noStale))
  have raw := selectTrace u fit cold log gates.service front gates.scans mask small owners
  exact atResult u fit cold (observeResult u fit cold small raw)

#assert_proof_axioms atFinishTest

theorem atGeneratedFinishTest {total : Nat} (u : DLayout.SharedInput B)
    (src : LayoutSource.Generated u total)
    (budget : ∀ d r, LayoutSource.selectedRows u total d r ≤ 44739242)
    (cold : v.state 0 = Pair.initial B) :
    AtResult u (LayoutSource.fits src budget) v X ↔ FinishTest v X := by
  refine ⟨finishTestOfAt u _ cold, ?_⟩
  intro test
  obtain ⟨log,good⟩ := (finishTest_iff cold).mp test
  exact (atStream u src budget cold log).mpr good

#assert_proof_axioms finishTestOfAt
#assert_proof_axioms streamAtFinish
#assert_proof_axioms finishTest_iff
#assert_proof_axioms finishTest_iff_rf
#assert_proof_axioms atGeneratedFinishTest

namespace Choices
open LayoutSource

variable {a : Tensor.Arrays} {E : Nat} (h : Tensor.Guards E) (ok : Tensor.Domain a E)
    (lag : Fin 3) (pad : Tensor.Padding)

theorem tensorAtLengthFinishTest (room : a.length 0 + a.length 1 ≤ 44739242)
    {v : Pair.Trace (Tensor.app a E lag)} {X : Execution Pulse.Node Nat}
    (cold : v.state 0 = Pair.initial (Tensor.app a E lag)) :
    let B := Tensor.app a E lag
    let u := Tensor.supply h ok lag pad
    (Model.batch u = Tensor.batch a ∧ LayoutSource.Channel.Split B ∧
      (∀ s ch d r, Notify.written (Tensor.batch a) (Tensor.raw a) E s ch d r = B.words ch d r s) ∧
      ∃ fit : ∀ d, Q1.Progress.Output.Evening.Fits B d,
        AtResult u fit v X) ↔ FinishTest v X := by
  intro B u
  constructor
  · rintro ⟨_,_,_,fit,out⟩
    exact finishTestOfAt u fit cold out
  · intro test
    obtain ⟨log,good⟩ := (finishTest_iff cold).mp test
    obtain ⟨same,shape,metadata,fit,equiv⟩ := tensorAtLength h ok lag pad room cold log
    exact ⟨same,shape,metadata,fit,equiv.mpr good⟩

#assert_proof_axioms tensorAtLengthFinishTest

variable {c : ReceiveKey.Bit.Capture} {g : Fin 8}

theorem tensorAtPeerFinishTest {bs : Budget.World}
    (input : bs g = Tensor.batch a)
    (peers : ∀ d r, ReceiveKey.PeerPrefix (c.prefixes (d,r)) (Budget.rows bs (E/16) d r) g)
    (room : ∀ d r, ((c.prefixes (d,r)).atPeer g).total ≤ 44739242)
    {v : Pair.Trace (Tensor.app a E lag)} {X : Execution Pulse.Node Nat}
    (cold : v.state 0 = Pair.initial (Tensor.app a E lag)) :
    let B := Tensor.app a E lag
    let u := Tensor.supply h ok lag pad
    (Model.batch u = Tensor.batch a ∧ LayoutSource.Channel.Split B ∧
      (∀ s ch d r, Notify.written (Tensor.batch a) (Tensor.raw a) E s ch d r = B.words ch d r s) ∧
      (∀ d r, ReceiveKey.Counts (c.prefixes (d,r)) g B d r) ∧
      ∃ fit : ∀ d, Q1.Progress.Output.Evening.Fits B d,
        AtResult u fit v X) ↔ FinishTest v X := by
  intro B u
  constructor
  · rintro ⟨_,_,_,_,fit,out⟩
    exact finishTestOfAt u fit cold out
  · intro test
    obtain ⟨log,good⟩ := (finishTest_iff cold).mp test
    obtain ⟨same,shape,metadata,counts,fit,equiv⟩ := tensorAtPeer (c := c) (g := g) (bs := bs) (v := v) (X := X) h ok lag pad input peers room cold log
    exact ⟨same,shape,metadata,counts,fit,equiv.mpr good⟩

#assert_proof_axioms tensorAtPeerFinishTest

end Choices
end Q1.OccurrenceDelivery.SourceCall
