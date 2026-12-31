import EVSameCore
import EVWireCanon
import EVWireReflect

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open EveningC (Read)
open WireBridge
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}
    {z : Supplied u fit h done} {p : Posting v}
    {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}

local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

structure CanonicalExecution (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) : Prop
    extends SameExecution z p H Y where
  attached : WireBridge.Attached z p H Y
  full : Consistent (WireBridge.code z p H) (WireBridge.run z p H Y)
  cuts : ∀ k, Consistent (maskP (WireBridge.code z p H) (slice z p k))
    (maskX (WireBridge.run z p H Y) (slice z p k))
  conflicts : ∀ k a b, conflict (WireBridge.base z p H) a b →
    ((maskX (WireBridge.run z p H Y) (slice z p k)).cause (.inl a) (.inl b) ↔
      (maskX Y (Live z p k)).cause a b)
  reads : ∀ k r w val,
    Read (maskP (WireBridge.code z p H) (slice z p k)) (maskX (WireBridge.run z p H Y) (slice z p k))
      (.inl r) (.inl w) val ↔
    Read (maskP (WireBridge.base z p H) (Live z p k)) (maskX Y (Live z p k)) r w val

local notation "model0" => W2.Rise.model u fit h done

theorem canonicalExecution
    {J : Checks p → (model0).source.g.E} {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Recorded model0 p J Z) :
    CanonicalExecution model0 p J Z := by
  have bound := WireBridge.linked fixed0 g
  exact ⟨sameExecution fixed0 g,bound,bound.valid,bound.restrict,
    Fuse.cutConflicts fixed0 g bound,fun k _ _ _ => dataReadAt_iff bound k⟩

#assert_proof_axioms canonicalExecution
#print axioms canonicalExecution
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
