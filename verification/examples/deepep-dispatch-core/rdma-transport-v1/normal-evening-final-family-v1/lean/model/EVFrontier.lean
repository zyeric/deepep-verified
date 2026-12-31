import EVResponses
import EVSourceOrder

/-! Retained native prefixes and their actual work in progress.
The observed cut may precede either copy's service. The returned
response is on w; no future step of the input trace is assumed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join WireLog
set_option maxRecDepth 65536
set_option maxHeartbeats 39000000

variable {B : Launch} {v w : Pair.Trace B} {m n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {p : Posting w} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}

structure Frontier (z : Supplied u fit h done) (p : Posting w)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (v : Pair.Trace B) (k : Nat) : Prop where
  state : v.state k = w.state k
  log : cutAt v k = cutAt w k ∧ ∀ i : Fin k, stepAt v i = stepAt w i
  forward : ∀ c d r s q, ForwardDue (cutAt v k) c d r s q →
    ∃ x : Visit w d m, EveningC.Identifies x.row c s r q ∧ VisitWait z p H Y x ∧
      x.clock.copy < k ∧ k ≤ x.clock.wait ∧ x.clock.wait < m ∧
      (∀ j, Outgoing x k j ↔ j = x.clock.wait) ∧
      ∀ y : Visit w d m, EveningC.Identifies y.row c s r q → y = x
  receiver : ∀ c d r i, ReceiverDue (cutAt v k) c d r i →
    ∃ x : Visit w d m, x.row.r = r ∧ x.row.item.point = ⟨c,i⟩ ∧ VisitWait z p H Y x ∧
      x.clock.read < k ∧ k ≤ x.clock.finish ∧ x.clock.finish < m ∧
      (∀ j, Incoming x k j ↔ j = x.clock.finish) ∧
      ∀ y : Visit w d m, y.row.r = r → y.row.item.point = ⟨c,i⟩ → y = x
  waiting : ∀ c d r,
    ((v.state k c).waiting (B.slice c) (.waitCopy d r) →
      ∃ x : Visit w d m, x.row.item.point.channel = c ∧ x.row.r = r ∧
        VisitWait z p H Y x ∧ (x.clock.copy < k ∧ k ≤ x.clock.wait) ∧
        ∀ y : Visit w d m, y.row.item.point.channel = c → y.row.r = r →
          y.clock.copy < k → k ≤ y.clock.wait → y = x) ∧
    ((v.state k c).waiting (B.slice c) (.finishRead d r) →
      ∃ x : Visit w d m, x.row.r = r ∧
        x.row.item.point = ⟨c,(((cutAt v k).counters c).port d r).done⟩ ∧
        VisitWait z p H Y x ∧ (x.clock.read < k ∧ k ≤ x.clock.finish) ∧
        (cutAt v k).receiverCopy c d r = some (receiptEnd x))
  fifo : ∀ c d s x,
    (x ∈ (cutAt v k).data c d s →
      ∃ j, k ≤ j ∧ j < m ∧ Extra.Fifo.At (Extra.Fifo.landed (w.channel c) d s) j x ∧
        (w.channel c).site j = .deliver d s ∧
        ∀ t, Extra.Fifo.At (Extra.Fifo.landed (w.channel c) d s) t x → t = j) ∧
    (x ∈ (cutAt v k).grants c d s →
      ∃ j, k ≤ j ∧ j < m ∧ Extra.Fifo.At (Extra.Fifo.applied (w.channel c) d s) j x ∧
        (w.channel c).site j = .apply d s ∧
        ∀ t, Extra.Fifo.At (Extra.Fifo.applied (w.channel c) d s) t x → t = j)

theorem frontier (g : Realized z p H Y) (same : Viability.PairedSame v w n) (le : k ≤ n) :
    Frontier z p H Y v k := by
  have fix0 := g.strength.fixed
  have rec0 := g.recorded
  have sched := (Transit.services h.cold).mpr fix0.base.endpoint.progress.service
  have cut := cutAt_across same le
  have paired := stateAcross same le
  refine ⟨paired,prefixAcross same le,?_,?_,?_,?_⟩
  · intro c d r s q pending
    rw [cut] at pending
    obtain ⟨x,id0,ok,⟨lo,hi⟩,one⟩ := forwardOwner fix0 rec0 pending
    have ord := x.line.ordered
    refine ⟨x,id0,ok,lo,hi,by omega,?_,one⟩
    intro j
    rw [outgoing_iff x (sched.copy _) k j]
    exact ⟨fun a => a.2.2,fun eq => ⟨lo,hi,eq⟩⟩
  · intro c d r i pending
    rw [cut] at pending
    obtain ⟨x,rank,point,ok,⟨lo,hi⟩,one⟩ := receiverOwner fix0 rec0 pending
    have ord := x.line.ordered
    refine ⟨x,rank,point,ok,lo,hi,by omega,?_,one⟩
    intro j
    rw [incoming_iff x (sched.copy _) k j]
    exact ⟨fun a => a.2.2,fun eq => ⟨lo,hi,eq⟩⟩
  · intro c d r
    rw [paired,cut]
    exact ⟨fun on => forwardWaiting fix0 rec0 on,fun on => receiverWaiting fix0 rec0 on⟩
  intro c d s x
  rw [cut]
  have required := sched.transport c k d s x
  have bound (j) (lt : (w.channel c).cut j ≠ (w.channel c).cut (j+1)) : j < m := by
    apply Nat.lt_of_not_ge
    intro ge
    apply lt
    change (w.state j c).cut _ = (w.state (j+1) c).cut _
    rw [done.stays j ge,done.stays (j+1) (by omega)]
  constructor
  · intro mem
    obtain ⟨j,late,hit,site,only⟩ := required.1 mem
    refine ⟨j,late,bound j ?_,hit,site,only⟩
    intro eq
    exact Nat.ne_of_lt hit.1 (congrArg (fun a => (a.link d s).published) eq)
  intro mem
  obtain ⟨j,late,hit,site,only⟩ := required.2 mem
  refine ⟨j,late,bound j ?_,hit,site,only⟩
  intro eq
  exact Nat.ne_of_lt hit.1 (congrArg (fun a => (a.link d s).applied) eq)

#assert_proof_axioms frontier
#print axioms frontier
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
