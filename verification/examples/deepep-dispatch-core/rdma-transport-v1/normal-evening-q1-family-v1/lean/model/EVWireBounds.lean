import EVWireEdges
import EVConflict

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Program Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open N9.CoordinatorWindow.Projected (activeLane)
open Entrance Channel FieldOrder Join
open W2.Full (Op)
open Pulse (Node Writes Reads)
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}
    {z : Supplied u fit h done} {p : Posting v}
    {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}

abbrev Attached (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) :=
  Fuse.Extra (base z p H) Y (Pulse.code v n) (Pulse.run v n)
    (publish z p H) (observe z p H) (Live z p) (Pulse.live v n) (Fuse.anchor H)

/-- The required physical order is only used on actual named data
operations that an effective control handoff can connect. -/
def Cells (z : Supplied u fit h done) (p : Posting v) (a : Carrier z p) :=
  ∃ d, ∃ x : Visit v d n, ∃ op, a = node z p x op

theorem checkCell (fixed0 : OnGraph z) (g : Recorded z p H Y) (x : Checks p) :
    Cells z p (.inl (H x)) := by
  obtain ⟨d,a,eq,_⟩ := checkStore fixed0 g.binds g.run x
  exact ⟨d,a,.landing .mask,congrArg Sum.inl eq⟩

theorem sourceCell (fixed0 : OnGraph z) (g : Recorded z p H Y)
    {a w} (edge : SendsTo z p H a w) : Cells z p (Fuse.anchor H a) := by
  cases edge with
  | grant named _ => exact checkCell fixed0 g _
  | report named _ => exact checkCell fixed0 g _
  | land named _ => exact checkCell fixed0 g _
  | tail x _ => exact ⟨_,x,.publish,rfl⟩
  | head x _ => exact ⟨_,x,.finish,rfl⟩

theorem targetCell (fixed0 : OnGraph z) (g : Recorded z p H Y)
    {r b} (edge : UsedAt z p H r b) : Cells z p b := by
  cases edge with
  | reserve named => exact checkCell fixed0 g _
  | room x a => exact ⟨_,x,.put a,rfl⟩
  | consume x => exact ⟨_,x,.consume,rfl⟩
  | send named _ => exact checkCell fixed0 g _

theorem earlier (fixed0 : OnGraph z) (g : Recorded z p H Y) {k a}
    (seen : Live z p k a) : Live z p k (Fuse.anchor H a) := by
  cases a with
  | inl => exact seen
  | inr x => exact g.past k _ _ (checkRead g.actual fixed0 g.binds g.run x).earlier seen

theorem separated (fixed0 : OnGraph z) (g : Recorded z p H Y)
    {a w r b} (pub : publish z p H a w) (rf : Pulse.source v r = w) (obs : observe z p H r b) :
    ∃ k, Live z p k (Fuse.anchor H a) ∧ ¬Live z p k b := by
  have lt := (Pulse.backed h.words obs.1).2.2.2
  rw [rf] at lt
  exact ⟨_,earlier fixed0 g pub.2.1,fun hit => Nat.not_le.mpr lt (obs.2.1 _ hit)⟩

#assert_proof_axioms checkCell
#assert_proof_axioms sourceCell
#assert_proof_axioms targetCell
#assert_proof_axioms earlier
#assert_proof_axioms separated
#print axioms separated
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
