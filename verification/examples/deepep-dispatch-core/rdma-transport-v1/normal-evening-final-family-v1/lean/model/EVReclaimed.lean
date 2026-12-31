import EVHeadReturn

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

/-- One receipt pays for every older use of that slot, on each reader.
It can originate strictly after the first grant clearing a particular
older ticket. The two records coincide precisely at the crossing. -/
structure Reclaimed (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (d c : D) (s : S) (q : Nat) (y : Checks p)
    (t send land i close report pack issue applyAt read request amount : Nat) : Prop extends
    Repayment z p H Y d c s q y t send land i close report pack issue applyAt read request amount where
  versions : ∀ old, old < q → old % 4 = q % 4 →
    ∃ j grant, Protection z p H Y d c s old j ∧ Refund z p H Y d c s old j grant ∧
      j ≤ applyAt ∧ (j = applyAt ↔ appliedPrefix v c d s applyAt ≤ old) ∧
      (j = applyAt → grant = issue) ∧
      (j < applyAt → appliedPrefix v c d s (j+1) < amount ∧ grant < issue) ∧
      ∀ k, applyAt < k → k ≤ m → ¬(cutAt v k).RdmaUnreclaimed c d s old
  replay : ∀ old, old < q → old % 4 = q % 4 → ∀ r : R, ∃ x : Checks p,
    CheckKey x d c s r old ∧ (∀ x', CheckKey x' d c s r old → x' = x) ∧
    Y.coherence (.inl (H x)) (.inl (H y)) ∧
    ∀ k, ∀ T, Consistent (mp0 (WireBridge.code z p H) (slice z p k)) T → Observed v m k T →
      (Passing (mp0 (WireBridge.code z p H) (slice z p k)) T
        (.inl (.inr x)) (.inr (giveAt c d s applyAt)) (.inr (takeAt c d s read))
        (.inl (.inl (H y))) amount ↔ land < k)

theorem reclaim (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (rep : Repayment z p H Y d c s q y t send land i close report pack issue applyAt read request amount) :
    Reclaimed z p H Y d c s q y t send land i close report pack issue applyAt read request amount := by
  refine ⟨rep,fun _ => credited fixed0 g rep,?_⟩
  intro old lt eq lane
  obtain ⟨_,_,_,_,_,_,_,lanes⟩ := rep.wire.all old lt eq
  obtain ⟨_,_,_,_,a,prior,flow,_⟩ := lanes lane
  exact ⟨a,prior.record.key,prior.unique,prior.coherent,fun l _ ok obs =>
    (replayRelay flow ok obs).trans (rep.bill.ticket.2.1.physical l)⟩

structure CreditTimeline (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) : Prop where
  tickets : ∀ d c s q, q < (B.slice c).total d s →
    ∃ j, Protection z p H Y d c s q j ∧ ∀ l, Protection z p H Y d c s q l → l = j
  grants : ∀ d c s q, q < (B.slice c).total d s → 4 ≤ q →
    ∃ y t send land i close report pack issue applyAt read request amount,
      Reclaimed z p H Y d c s q y t send land i close report pack issue applyAt read request amount
  heads : ∀ d, ∀ a : Visit v d m,
    ∃ j, HeadAtRow z p H Y a j ∧ ∀ l, HeadAtRow z p H Y a l → l = j

theorem creditTimeline (g : Resolved z p H Y) (rep : Repayments z p H Y) :
    CreditTimeline z p H Y := by
  have fixed0 := g.strength.fixed
  refine ⟨fun _ _ _ _ => everyTicket fixed0 g.recorded,?_,fun _ => firstHead fixed0 g.recorded⟩
  intro d c s q high big
  obtain ⟨a,tok,e,l,j,b,u0,o,n0,m0,r,w,b0,receipt⟩ := rep d c s q high big
  exact ⟨a,tok,e,l,j,b,u0,o,n0,m0,r,w,b0,reclaim fixed0 g.recorded receipt⟩

#assert_proof_axioms reclaim
#assert_proof_axioms creditTimeline
#print axioms creditTimeline
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
