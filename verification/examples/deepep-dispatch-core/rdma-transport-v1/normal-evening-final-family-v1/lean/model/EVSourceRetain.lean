import EVSourceVariant

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat} {a b : Carrier z p} {i j : Event p}

namespace SourceReads
local notation "guard0" => Join.guarded u h.cold p n
local notation "code0" => added z p guard0 H

open SourceOrder SourceVisit
open EveningC (Read)

/-- Everything below is about one Z. It includes all inspections and the
    matched reads even when there is no visit for the inspection. -/
structure Retains (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y Z : Execution (Carrier z p) Nat) : Prop where
  ok : Eligible z p H Y Z
  localOnly : ∀ k a b, (_root_.W2.Mask.execution Z (Live z p k)).cause a b ↔
    Chain (StepAt z p H k) a b
  transfer : ∀ d, ∀ x : Visit v d n, Actions z p H Z x ∧ Packet z p H Z x
  read : ∀ i a b val, Match z p i a → Read (added z p (Join.guarded u h.cold p n) H) Y a b val → Read (added z p (Join.guarded u h.cold p n) H) Z a b val
  inspect : ∀ q : Checks p,
    Z.readValue (.inr q) = Y.readValue (.inr q) ∧
    Read (added z p (Join.guarded u h.cold p n) H) Z (.inr q) (.inl (H q)) (Y.readValue (.inr q)) ∧
    ∀ k, Read (_root_.W2.Mask.program (added z p (Join.guarded u h.cold p n) H) (Live z p k))
      (_root_.W2.Mask.execution Z (Live z p k)) (.inr q)
        (.inl (H q)) (Y.readValue (.inr q)) ↔ Live z p k (.inr q)

theorem retains (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) :
    Retains z p H Y (leanest z p H Y) := by
  have ok := eligible g
  refine ⟨ok,?_,fun _ x => ⟨alsoActions ok.1 (actions fixed0 g x),
    alsoPacket g ok.1 ok.2.1 x⟩,fun _ _ _ _ => recovers g ok.1 ok.2.1,
    alsoCheck fixed0 g ok.1 ok.2.1⟩
  intro k a b
  constructor
  · exact fun hit => (SourceOrder.cutPath g hit.2.1).mp hit.2.2
  intro chain
  have live : Live z p k a ∧ Live z p k b := by
    induction chain with
    | edge e => exact ⟨e.1,e.2.1⟩
    | join _ _ l r => exact ⟨l.1,r.2⟩
  exact ⟨live.1,live.2,(SourceOrder.cutPath g live.2).mpr chain⟩

#assert_proof_axioms retains
#print axioms retains
end SourceReads
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
