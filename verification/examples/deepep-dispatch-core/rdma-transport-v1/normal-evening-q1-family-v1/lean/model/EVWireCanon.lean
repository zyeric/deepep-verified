import EVWireBounds
import EVReturn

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

section Canonical
local notation "model0" => W2.Rise.model u fit h done

/-- A return may cross slots. The old check's writer and the target
are named cells, separated by a cut strictly before the reading tick.
No all-cause reflection or global chronological order is a premise. -/
theorem returnToData
    {J : Checks p → (model0).source.g.E} {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Recorded model0 p J Z)
    (a w r b) (pub : publish model0 p J a w) (rf : Pulse.source v r = w)
    (obs : observe model0 p J r b) : Z.cause (Fuse.anchor J a) b := by
  obtain ⟨k,lo,hi⟩ := separated fixed0 g pub rf obs
  obtain ⟨_,x,op,eq⟩ := sourceCell fixed0 g pub.2.2
  obtain ⟨_,y,op',rfl⟩ := targetCell fixed0 g obs.2.2
  rw [eq] at lo ⊢
  exact Fuse.nodes fixed0 g x y op op' k lo hi

theorem linked
    {J : Checks p → (model0).source.g.E} {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Recorded model0 p J Z) : Attached model0 p J Z :=
  Fuse.attached fixed0 g (Pulse.valid h.words)
    (fun _ _ => and_congr Pulse.rd.symm Iff.rfl)
    (Pulse.atCut h.words) (Pulse.early h.words) Pulse.coEarly
    (fun _ _ => occurs fixed0) (fun _ _ => used) (returnToData fixed0 g)
end Canonical

#assert_proof_axioms returnToData
#assert_proof_axioms linked
#print axioms linked
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
