import EVWireSync
import EVPulseAcross

/-! The checked graph is a function of one fixed z, p, H and Y.
There is no second choice of carrier, mask writer, posting, trace or
initial state in these interfaces. Cuts restrict this very execution.
Consistency of the mixed graph needs the cell order available for
the canonical Rise instance. The generic result does not assume it. -/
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

structure SameExecution (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) : Prop where
  recorded : Recorded z p H Y
  controls : Consistent (Pulse.code v n) (Pulse.run v n)
  past : ∀ k, _root_.W2.Mask.Past (WireBridge.run z p H Y) (slice z p k)
  supported : ∀ k, _root_.W2.Mask.Backed (WireBridge.code z p H) (WireBridge.run z p H Y) (slice z p k)
  fromPrefix : ∀ k, k ≤ n → maskX (WireBridge.run z p H Y) (slice z p k) = prefixRun z p H Y k
  nested : ∀ k l, k ≤ l →
    let P := WireBridge.code z p H
    let X := WireBridge.run z p H Y
    maskP (maskP P (slice z p l)) (slice z p k) = maskP P (slice z p k) ∧
    maskX (maskX X (slice z p l)) (slice z p k) = maskX X (slice z p k)
  transfer : ∀ v' : Pair.Trace B, ∀ m k, Viability.PairedSame v v' k → k ≤ n → k ≤ m →
    Pulse.Agreement v n v' m k
  frontier : ∀ k, (∀ e, slice z p n e → slice z p k e) ↔ n ≤ k
  data : ∀ r w a, Read (WireBridge.base z p H) Y r w a →
    ∀ k writer val, Read (maskP (WireBridge.code z p H) (slice z p k))
      (maskX (WireBridge.run z p H Y) (slice z p k)) (.inl r) writer val ↔
      writer = .inl w ∧ val = a ∧ Live z p k r
  words : ∀ r, Pulse.Reads v n r →
    ∀ k writer val, Read (maskP (WireBridge.code z p H) (slice z p k))
      (maskX (WireBridge.run z p H Y) (slice z p k)) (.inr r) writer val ↔
      writer = .inr (Pulse.source v r) ∧ val = Pulse.number v r ∧ Pulse.clock r ≤ k
  actual : ∀ c word i lane val k,
    (maskP (WireBridge.code z p H) (slice z p k)).access (.inr (.get c word i lane)) = .read ∧
    (maskX (WireBridge.run z p H Y) (slice z p k)).readValue (.inr (.get c word i lane)) = val ↔
      i < k ∧ i < n ∧ (v.offer i).channel = c ∧ (WireLog.stepView v i).read B lane = some (word,val)
  masks : Inspections z p H Y
  payments : WiredLedger z p H Y
  ports : ∀ d, ∀ x : Visit v d n, ∃ stop tick, PortRelay z p H Y x stop tick

theorem sameExecution (fixed0 : OnGraph z) (g : Recorded z p H Y) :
    SameExecution z p H Y :=
  ⟨g,Pulse.valid h.words,fun k => (WireBridge.closed fixed0 g k).past,WireBridge.backed g,
    fun _ le => cutEquals fixed0 g le,fun _ _ le => twoCuts fixed0 le,
    fun _ _ _ same le other => Pulse.across same le other,topEvents g,
    fun _ _ _ hit => dataExactAt g hit,fun _ hit => wordExactAt hit,
    fun _ _ _ _ _ _ => wordStep,inspections fixed0 g,wiredLedger fixed0 g,
    fun _ x => onPort fixed0 g x⟩

#assert_proof_axioms sameExecution
#print axioms sameExecution
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
