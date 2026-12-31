import DeepEP.Assumptions
import ODFixedPosting

/-! 4. Read the claim before opening the root proof.

This file does not import ODJointRealize. Statement spells out the full
length-bounded equivalence. The forward implication is the one to use for
a legal run. The reverse needs the entire result, including the polling
evidence. A snapshot of correct rows is insufficient. -/
namespace DeepEP
set_option autoImplicit false
open Q1.Progress Q1.Progress.Output
open Q1.OccurrenceDelivery Q1.OccurrenceDelivery.LayoutSource
open Q1.OccurrenceDelivery.SourceCall
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight (Established)
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open _root_.W2.Stream (Posting)

set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

/-- Same launch, same trace, same graph. The bound keeps address arithmetic
    in range. The caller supplies neither the receiver rows nor a finish time. -/
def Statement : Prop :=
  ∀ {schedule : Schedule} {a : Tensor.Arrays} {E : Nat}
    (h : Tensor.Guards E) (ok : ValidInput a E) (lag : Fin 3) (pad : Tensor.Padding),
    a.length 0 + a.length 1 ≤ 44739242 →
    ∀ {v : Run a E lag} {X : PollGraph},
    v.state 0 = Pair.initial (Tensor.app a E lag) →
    FollowsSchedule v schedule →
    let B := Tensor.app a E lag
    let u := Tensor.supply h ok lag pad
    (Model.batch u = Tensor.batch a ∧ Channel.Split B ∧
      (∀ s ch d r, Notify.written (Tensor.batch a) (Tensor.raw a) E s ch d r =
        B.words ch d r s) ∧
      ∃ fit : ∀ d, Q1.Progress.Output.Evening.Fits B d,
        AtResult u fit v X ∧ FixedPosting u fit v X) ↔ Conditions v X schedule

/-- A consequence of AtResult that exposes the output instead of hiding it
    behind a record. A posting q fixes when sends are issued. Choose H, Y
    and Z once for q. Those same witnesses must work at every later cut k.
    The rows come from reads in Z. They are not an arbitrary list selected
    to satisfy the permutation. -/
def FinishesAndDelivers {B : Launch} (u : DLayout.SharedInput B)
    (fit : ∀ d, Q1.Progress.Output.Evening.Fits B d) (v : Pair.Trace B)
    (X : PollGraph) : Prop :=
  ∃ m, FirstFinish v m ∧ ∃ call : Established u fit v m,
    let live := call.history.1.progress.readings m
    let stop := call.history.1.progress.first.1
    ∀ q : Posting v, ∃ H Y Z, OnPosting u fit live stop X q H Y Z ∧
      ∀ k, m ≤ k →
        Delivered (Model.batch u) (Model.layout u) (referenceRows u fit live stop q Z k) ∧
        ActualPairs u fit live stop q H Z k ∧ AtOutput u fit live stop q H Z k

theorem readResult {B : Launch} (u : DLayout.SharedInput B)
    (fit : ∀ d, Q1.Progress.Output.Evening.Fits B d) (v : Pair.Trace B)
    (X : PollGraph) (result : AtResult u fit v X) :
    FinishesAndDelivers u fit v X := by
  obtain ⟨m, _, call, posts⟩ := result
  refine ⟨m, call.history.1.progress.first, call, ?_⟩
  intro live stop q
  obtain ⟨H, Y, Z, post, _, cuts⟩ := posts q
  refine ⟨H, Y, Z, post, ?_⟩
  intro k later
  obtain ⟨cut, _, pairs, outputs⟩ := cuts k later
  exact ⟨(delivery_iff _ _ _).mp cut.delivery, pairs, outputs⟩

end DeepEP
