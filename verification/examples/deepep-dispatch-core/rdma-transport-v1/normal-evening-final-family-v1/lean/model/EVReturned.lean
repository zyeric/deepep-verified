import EVReserveInterval
import EVWireProjectAt

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open WireBridge
open Extra.Fifo (Cross)
open WireLog
set_option maxRecDepth 65536
set_option maxHeartbeats 670000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

variable {c : D} {q cut land send close report pack issue applyAt read request amount : Nat}
    {x y : Checks p}
local notation "rule" => Join.guarded u h.cold p m
local notation "orig" => Join.witness z p
local notation "mx0" => _root_.W2.Mask.execution
local notation "mp0" => _root_.W2.Mask.program

variable {old : Nat}

theorem credited (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (rep : Repayment z p H Y d c s q y t send land i close report pack issue applyAt read request amount)
    (lt : old < q) (slot : old % 4 = q % 4) :
    ∃ j grant, Protection z p H Y d c s old j ∧ Refund z p H Y d c s old j grant ∧
      j ≤ applyAt ∧ (j = applyAt ↔ appliedPrefix v c d s applyAt ≤ old) ∧
      (j = applyAt → grant = issue) ∧
      (j < applyAt → appliedPrefix v c d s (j+1) < amount ∧ grant < issue) ∧
      ∀ k, applyAt < k → k ≤ m → ¬(cutAt v k).RdmaUnreclaimed c d s old := by
  have high : old < (B.slice c).total d s :=
    Nat.lt_trans lt rep.bill.ticket.1.actual.path.inspect.live.2.2.2
  obtain ⟨j,prior,_⟩ := everyTicket fixed0 g high
  have number0 : appliedPrefix v c d s (applyAt+1) = amount :=
    rep.wire.origin.grant.amount.2
  have paid : old < appliedPrefix v c d s (applyAt+1) :=
    Nat.lt_of_lt_of_eq (rep.bill.older old lt slot).1 number0.symm
  have end0 : applyAt < m := by
    have bound := rep.bill.ordered
    omega
  have first : j ≤ applyAt := Nat.le_of_lt_succ
    ((prior.boundary.exact (applyAt+1) end0).mp ((Pulse.covers_iff end0).mpr paid))
  have early := Nat.lt_of_le_of_lt first end0
  obtain ⟨scan,return0⟩ := prior.issued early
  have crosses0 := prior.boundary.boundary early
  have mono (a b : Nat) (le : a ≤ b) :
      appliedPrefix v c d s a ≤ appliedPrefix v c d s b :=
    Evening.monotone (v.channel c) (.credit d s) le
  refine ⟨j,scan,prior,return0,first,?_,?_,?_,?_⟩
  · exact ⟨fun eq => eq ▸ crosses0.1,fun le => Extra.Fifo.once mono crosses0 ⟨le,paid⟩⟩
  · intro eq
    have at0 := rep.wire.origin.grant.issue
    rw [← number0,← eq] at at0
    exact (return0.only issue at0).symm
  · intro before
    have up : appliedPrefix v c d s (j+1) < amount := Nat.lt_of_le_of_lt
      (mono _ _ before) (Nat.lt_of_lt_of_eq rep.wire.origin.grant.amount.1 number0)
    have low := return0.sent.2
    have hi := rep.wire.origin.grant.issue.2
    refine ⟨up, Nat.lt_of_not_ge ?_⟩
    intro le
    have increasing : Extra.Fifo.issued (v.channel c) d s (issue+1) ≤
        Extra.Fifo.issued (v.channel c) d s (scan+1) :=
      (((v.channel c).grows (Nat.succ_le_succ le)).link d s).issued
    rw [low,hi] at increasing
    exact Nat.not_lt_of_ge increasing up
  intro k after last owes
  have seen := (prior.boundary.exact k last).mpr (Nat.lt_of_le_of_lt first after)
  exact ((Pulse.protectedRdma last).mp owes).2 seen

theorem replayRelay {a b : Carrier z p} {w r : Pulse.Node}
    (flow : Relay z p H Y a w r b amount)
    {T : Execution (Carrier z p ⊕ Pulse.Node) Nat}
    (ok : Consistent (mp0 (WireBridge.code z p H) (slice z p k)) T)
    (obs : Observed v m k T) :
    Passing (mp0 (WireBridge.code z p H) (slice z p k)) T
      (.inl a) (.inr w) (.inr r) (.inl b) amount ↔ Live z p k b := by
  refine (flow.forcedAt ok).trans ⟨And.left,?_⟩
  intro live
  have hit := (flow.through k).mpr live
  exact ⟨live,(obs _ flow.here.acquire hit.used.1.1).trans flow.here.exactRead.loaded⟩

#assert_proof_axioms credited
#assert_proof_axioms replayRelay
#print axioms replayRelay
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
