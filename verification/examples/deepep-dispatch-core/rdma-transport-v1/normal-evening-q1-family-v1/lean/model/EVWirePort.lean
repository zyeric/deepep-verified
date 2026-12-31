import EVWireRelay
import EVPortBirth

/-! The publication marker may occur before the release whose endpoint
is actually read. The identity of the endpoint, the read and the data
markers is not changed when we restrict the joint execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open Pulse (Node Reads Writes)
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {x : Visit v d n} {stop tick : Nat}

local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "tailAt" => postAt x.row.item.point.channel d x.row.r tick
local notation "askAt" => seenAt x.row.item.point.channel d x.row.r x.clock.read

structure PortRelay (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d n) (stop tick : Nat) : Prop where
  port : PortBirth z p H Y x stop tick
  flow : Relay z p H Y (node z p x .publish)
    (postAt x.row.item.point.channel d x.row.r tick)
    (seenAt x.row.item.point.channel d x.row.r x.clock.read) (node z p x .consume) stop
  cuts : ∀ k, Passing (maskP (code z p H) (slice z p k)) (maskX (run z p H Y) (slice z p k))
    (.inl (node z p x .publish)) (.inr (postAt x.row.item.point.channel d x.row.r tick))
    (.inr (seenAt x.row.item.point.channel d x.row.r x.clock.read))
    (.inl (node z p x .consume)) stop ↔ x.clock.read < k

theorem portRelay (fixed0 : OnGraph z) (b : PortBirth z p H Y x stop tick) :
    PortRelay z p H Y x stop tick := by
  have ask : Reads v n askAt := ⟨b.release.bounds.2.2,b.release.asks⟩
  have rf : Pulse.source v askAt = tailAt := Pulse.source_iff.mpr b.release.birth
  have put : Writes v n tailAt := rf ▸ (Pulse.backed h.words ask).1
  have before := (b.cuts (tick+1)).1.mpr (Nat.lt_succ_of_le b.release.bounds.1)
  have covered := Nat.lt_of_lt_of_eq b.window.2.1
    (b.release.birth.value.trans b.release.exactValue).symm
  have pub : publish z p H (node z p x .publish) tailAt := ⟨put,before,.tail x covered⟩
  have obs : observe z p H askAt (node z p x .consume) :=
    ⟨ask,fun k => (b.cuts k).2.1.mp,.consume x⟩
  have flow := relay (Y := Y) fixed0 pub rf obs b.release.exactValue
  exact ⟨b,flow,fun k => (flow.through k).trans (b.cuts k).2.1⟩

theorem onPort (fixed0 : OnGraph z) (g : Recorded z p H Y) (x : Visit v d n) :
    ∃ stop tick, PortRelay z p H Y x stop tick := by
  obtain ⟨stop,tick,b⟩ := visitPortBirth (g.visits d x)
  exact ⟨stop,tick,portRelay fixed0 b⟩

#assert_proof_axioms portRelay
#assert_proof_axioms onPort
#print axioms onPort
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
