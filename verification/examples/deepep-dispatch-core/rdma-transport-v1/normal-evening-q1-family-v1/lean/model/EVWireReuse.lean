import EVWireRelay
import EVWireHead

/-! Return credit for a physical NVL slot. The first head crossing
and the source of the later cached read can be different versions.
The latter is selected by the raw history, on one given read. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (Use)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {x y : Visit v d n}

local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "chan" => x.row.item.point.channel
local notation "port" => x.row.r
local notation "localRun" => v.channel x.row.item.point.channel

structure ReuseRelay (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x y : Visit v d n) (write read : Nat) : Prop where
  selected : HeadReuse z p H x y.clock.copy write read
  every : ∀ a : Use, Relay z p H Y (node z p x .finish)
    (headAt x.row.item.point.channel d x.row.r write)
    (headAskAt x.row.item.point.channel d x.row.r read) (node z p y (.put a))
    ((v.channel x.row.item.point.channel).owner d x.row.r y.clock.copy).nvlHead
  cuts : ∀ a : Use, ∀ k, Passing (maskP (code z p H) (slice z p k))
    (maskX (run z p H Y) (slice z p k)) (.inl (node z p x .finish))
    (.inr (headAt x.row.item.point.channel d x.row.r write))
    (.inr (headAskAt x.row.item.point.channel d x.row.r read)) (.inl (node z p y (.put a)))
    ((v.channel x.row.item.point.channel).owner d x.row.r y.clock.copy).nvlHead ↔ y.clock.copy < k

theorem reuseRelay (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (channel : y.row.item.point.channel = chan) (samePort : y.row.r = port)
    (later : x.row.item.point.index < y.row.item.point.index)
    (slot : x.row.item.point.index % 4 = y.row.item.point.index % 4) :
    ∃ write read, ReuseRelay z p H Y x y write read := by
  have act := y.line.path.copy
  rw [channel,samePort] at act
  have endCopy := y.line.path.order
  have endRow := y.line.ended
  have endAt : y.clock.copy ≤ n := by omega
  obtain ⟨write,read,grant⟩ := onHeadReuse g x act later slot endAt
  have wrapped : 4 ≤ y.row.item.point.index := by omega
  have see (a : Use) :
      observe z p H (headAskAt chan d port read) (node z p y (.put a)) := by
    refine ⟨grant.request,?_,.room y a channel samePort wrapped grant.bounds.2.2
      grant.log grant.last act.space.1⟩
    intro k hit
    have date : y.clock.copy < k := (nodeGate fixed0 p y (.put a) k).mp hit
    exact Nat.lt_trans grant.bounds.2.2 date
  have actual (a : Use) := relay (Y := Y) fixed0 grant.publication grant.source (see a) grant.cached.symm
  exact ⟨write,read,grant,actual,fun a k => ((actual a).through k).trans
    (nodeGate fixed0 p y (.put a) k)⟩

#assert_proof_axioms reuseRelay
#print axioms reuseRelay
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
