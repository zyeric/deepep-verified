import ODJointIssued
import ODFixedPosting

/-! Both interfaces keep the input arrays, launch, injected raw stream
and execution. The source test discharges progress before materializing
the output. Recovery of its assumptions is a separate direction. -/
namespace Q1.OccurrenceDelivery.SourceCall.Choices
open CommVerify.EventGraph (Execution)
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open LayoutSource

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
  {dispatch : Retry.Crew.Dispatch}

theorem issuedOfOutput (u : DLayout.SharedInput B)
    (fit : ∀ d, Q1.Progress.Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) (steps : Retry.Crew.Follows v dispatch)
    (out : AtResult u fit v X) :
    RawInput v X dispatch ∧ LowInput v X dispatch :=
  issuedNecessary cold steps (finishTestOfAt u fit cold out)

theorem materialized {total : Nat} (u : DLayout.SharedInput B)
    (src : Generated u total) (room : ∀ d r, selectedRows u total d r ≤ 44739242)
    (cold : v.state 0 = Pair.initial B) (steps : Retry.Crew.Follows v dispatch)
    (input : RawInput v X dispatch) :
    let fit := LayoutSource.fits src room
    ∃ b : Nat, Poll.Misses.build v.origin b v.offer = v ∧ Poll.Misses.Accepts v b ∧
      AtResult u fit v X ∧ FixedPosting u fit v X ∧
        ∀ e : Retry.Crew.Dispatch, Retry.Crew.Follows v e → Retry.Crew.Demand.Once v e ∧
          ∀ G : Execution Pulse.Node Nat,
            (AtResult u fit v G ↔ Poll.Stream v G) ∧
            (RawInput v G e ↔ Poll.Stream v G) ∧ (LowInput v G e ↔ Poll.Stream v G) := by
  intro fit
  obtain ⟨b,same,paid,later⟩ := issuedBudget cold steps input
  have out := (atGeneratedFinishTest (v := v) (X := X) u src room cold).mpr
    (rawSufficient cold steps input)
  refine ⟨b,same,paid,out,fixedPostingOfAt u fit cold out,?_⟩
  intro e follows
  obtain ⟨once,iffG⟩ := later e follows
  exact ⟨once,fun G =>
    ⟨(atGeneratedFinishTest (v := v) (X := G) u src room cold).trans (iffG G).1,(iffG G).2⟩⟩

#assert_proof_axioms issuedOfOutput
#assert_proof_axioms materialized

variable {a : Tensor.Arrays} {E : Nat} (h : Tensor.Guards E) (ok : Tensor.Domain a E)
    (lag : Fin 3) (pad : Tensor.Padding)

theorem tensorAtLengthRawIff (room : a.length 0 + a.length 1 ≤ 44739242)
    {v : Pair.Trace (Tensor.app a E lag)} {X : Execution Pulse.Node Nat}
    (cold : v.state 0 = Pair.initial (Tensor.app a E lag))
    (steps : Retry.Crew.Follows v dispatch) :
    let B := Tensor.app a E lag
    let u := Tensor.supply h ok lag pad
    (Model.batch u = Tensor.batch a ∧ LayoutSource.Channel.Split B ∧
      (∀ s ch d r, Notify.written (Tensor.batch a) (Tensor.raw a) E s ch d r = B.words ch d r s) ∧
      ∃ fit : ∀ d, Q1.Progress.Output.Evening.Fits B d,
        AtResult u fit v X ∧ FixedPosting u fit v X) ↔ RawInput v X dispatch := by
  intro B u
  constructor
  · rintro ⟨_,_,_,fit,out,_⟩
    exact (issuedOfOutput u fit cold steps out).1
  intro conditions
  have ready := rawSufficient cold steps conditions
  obtain ⟨same,split,notifyWords,fit,out⟩ :=
    (tensorAtLengthFinishTest (v := v) (X := X) h ok lag pad room cold).mpr ready
  exact ⟨same,split,notifyWords,fit,out,fixedPostingOfAt u fit cold out⟩

#assert_proof_axioms tensorAtLengthRawIff

theorem tensorAtLengthLowIff (room : a.length 0 + a.length 1 ≤ 44739242)
    {v : Pair.Trace (Tensor.app a E lag)} {X : Execution Pulse.Node Nat}
    (cold : v.state 0 = Pair.initial (Tensor.app a E lag))
    (steps : Retry.Crew.Follows v dispatch) :
    let B := Tensor.app a E lag
    let u := Tensor.supply h ok lag pad
    (Model.batch u = Tensor.batch a ∧ LayoutSource.Channel.Split B ∧
      (∀ s ch d r, Notify.written (Tensor.batch a) (Tensor.raw a) E s ch d r = B.words ch d r s) ∧
      ∃ fit : ∀ d, Q1.Progress.Output.Evening.Fits B d,
        AtResult u fit v X ∧ FixedPosting u fit v X) ↔ LowInput v X dispatch := by
  intro B u
  constructor
  · rintro ⟨_,_,_,fit,out,_⟩
    exact (issuedOfOutput u fit cold steps out).2
  intro conditions
  have ready := lowSufficient cold steps conditions
  obtain ⟨same,split,notifyWords,fit,out⟩ :=
    (tensorAtLengthFinishTest (v := v) (X := X) h ok lag pad room cold).mpr ready
  exact ⟨same,split,notifyWords,fit,out,fixedPostingOfAt u fit cold out⟩

#assert_proof_axioms tensorAtLengthLowIff

variable {c : ReceiveKey.Bit.Capture} {g : Fin 8}
theorem tensorAtPeerRawIff {bs : Budget.World}
    (input : bs g = Tensor.batch a)
    (peers : ∀ d r, ReceiveKey.PeerPrefix (c.prefixes (d,r)) (Budget.rows bs (E/16) d r) g)
    (room : ∀ d r, ((c.prefixes (d,r)).atPeer g).total ≤ 44739242)
    {v : Pair.Trace (Tensor.app a E lag)} {X : Execution Pulse.Node Nat}
    (cold : v.state 0 = Pair.initial (Tensor.app a E lag))
    (steps : Retry.Crew.Follows v dispatch) :
    let B := Tensor.app a E lag
    let u := Tensor.supply h ok lag pad
    (Model.batch u = Tensor.batch a ∧ LayoutSource.Channel.Split B ∧
      (∀ s ch d r, Notify.written (Tensor.batch a) (Tensor.raw a) E s ch d r = B.words ch d r s) ∧
      (∀ d r, ReceiveKey.Counts (c.prefixes (d,r)) g B d r) ∧
      ∃ fit : ∀ d, Q1.Progress.Output.Evening.Fits B d,
        AtResult u fit v X ∧ FixedPosting u fit v X) ↔ RawInput v X dispatch := by
  intro B u
  constructor
  · rintro ⟨_,_,_,_,fit,out,_⟩
    exact (issuedOfOutput u fit cold steps out).1
  intro conditions
  have ready := rawSufficient cold steps conditions
  obtain ⟨same,split,notifyWords,counts,fit,out⟩ :=
    (tensorAtPeerFinishTest (c := c) (g := g) (bs := bs) (v := v) (X := X)
      h ok lag pad input peers room cold).mpr ready
  exact ⟨same,split,notifyWords,counts,fit,out,fixedPostingOfAt u fit cold out⟩

#assert_proof_axioms tensorAtPeerRawIff

theorem tensorAtPeerLowIff {bs : Budget.World}
    (input : bs g = Tensor.batch a)
    (peers : ∀ d r, ReceiveKey.PeerPrefix (c.prefixes (d,r)) (Budget.rows bs (E/16) d r) g)
    (room : ∀ d r, ((c.prefixes (d,r)).atPeer g).total ≤ 44739242)
    {v : Pair.Trace (Tensor.app a E lag)} {X : Execution Pulse.Node Nat}
    (cold : v.state 0 = Pair.initial (Tensor.app a E lag))
    (steps : Retry.Crew.Follows v dispatch) :
    let B := Tensor.app a E lag
    let u := Tensor.supply h ok lag pad
    (Model.batch u = Tensor.batch a ∧ LayoutSource.Channel.Split B ∧
      (∀ s ch d r, Notify.written (Tensor.batch a) (Tensor.raw a) E s ch d r = B.words ch d r s) ∧
      (∀ d r, ReceiveKey.Counts (c.prefixes (d,r)) g B d r) ∧
      ∃ fit : ∀ d, Q1.Progress.Output.Evening.Fits B d,
        AtResult u fit v X ∧ FixedPosting u fit v X) ↔ LowInput v X dispatch := by
  intro B u
  constructor
  · rintro ⟨_,_,_,_,fit,out,_⟩
    exact (issuedOfOutput u fit cold steps out).2
  intro conditions
  have ready := lowSufficient cold steps conditions
  obtain ⟨same,split,notifyWords,counts,fit,out⟩ :=
    (tensorAtPeerFinishTest (c := c) (g := g) (bs := bs) (v := v) (X := X)
      h ok lag pad input peers room cold).mpr ready
  exact ⟨same,split,notifyWords,counts,fit,out,fixedPostingOfAt u fit cold out⟩

#assert_proof_axioms tensorAtPeerLowIff

end Q1.OccurrenceDelivery.SourceCall.Choices
