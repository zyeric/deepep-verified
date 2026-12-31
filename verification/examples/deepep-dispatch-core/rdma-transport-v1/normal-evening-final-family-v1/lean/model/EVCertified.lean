import EVExecution
import EVMixedFailure
import EVMixedQuery
import EVReclaimed

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 1080000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
open Pulse (Node)
open WireBridge (Observed slice)
open EveningC (Read)
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution
local notation "msk" => Live model0 p
local notation "joinedP" f:arg l:arg => _root_.W2.Mask.program (WireBridge.code model0 p f)
    (WireBridge.slice model0 p l)
local notation "joinedY" f:arg x:arg l:arg => _root_.W2.Mask.execution (WireBridge.run model0 p f x)
    (WireBridge.slice model0 p l)

/-- Comparison and replay results each range over a freshly chosen
cut execution, including the actual witness at that cut. -/
structure AtCut (a : Posting v) (f : Checks a → (model0).source.g.E)
    (X : Execution (Carrier model0 a) Nat) (l : Nat) : Prop where
  localOrder : ∀ i j, (cutY X (Live model0 a l)).cause i j ↔
    Chain (LocalStep u fit h done a f l) i j
  least : ∀ i j, (cutY (WireBridge.run model0 a f X) (slice model0 a l)).cause i j ↔
    ∀ T, Consistent (cutP (WireBridge.code model0 a f) (slice model0 a l)) T → Observed v n l T →
      Enforces u fit h done a f l (Fuse.dataPart T) → T.cause i j
  belongs :
    let T := cutY (WireBridge.run model0 a f X) (slice model0 a l)
    Consistent (cutP (WireBridge.code model0 a f) (slice model0 a l)) T ∧ Observed v n l T ∧
      Enforces u fit h done a f l (Fuse.dataPart T) ∧ Signals v n l T
  test : ∀ T, Consistent (cutP (WireBridge.code model0 a f) (slice model0 a l)) T →
    ((∀ i j, (cutY (WireBridge.run model0 a f X) (slice model0 a l)).cause i j → T.cause i j) ↔
      Enforces u fit h done a f l (Fuse.dataPart T) ∧ Signals v n l T)
  reads : ∀ (rf : Carrier model0 a ⊕ Node → Carrier model0 a ⊕ Node) (val : Carrier model0 a ⊕ Node → Nat),
    let P := cutP (WireBridge.code model0 a f) (slice model0 a l)
    let Z := cutY (WireBridge.run model0 a f X) (slice model0 a l)
    (∃ T, Consistent P T ∧ Observed v n l T ∧
      Enforces u fit h done a f l (Fuse.dataPart T) ∧ T.readsFrom = rf ∧ T.readValue = val) ↔
    (∀ r, P.access r = .read → P.access (rf r) = .write ∧ P.address (rf r) = P.address r ∧
      val r = P.writeValue (rf r) ∧ (Named u fit h done a r → rf r = Z.readsFrom r))
  query : ∀ T, Consistent (cutP (WireBridge.code model0 a f) (slice model0 a l)) T →
    Enforces u fit h done a f l (Fuse.dataPart T) → ∀ d r s t j,
      n ≤ l ∧ (Output.keys B d r)[j]? = some (s,t) ↔ Reports u fit h done a f X l T d r s t j
  writers : ∀ T, Consistent (cutP (WireBridge.code model0 a f) (slice model0 a l)) T →
    Enforces u fit h done a f l (Fuse.dataPart T) → ∀ d, ∀ x : Visit v d n, ∀ field (w : Carrier model0 a ⊕ Node) word,
      let P := cutP (WireBridge.code model0 a f) (slice model0 a l)
      let host : Carrier model0 a := .inl (DHost.sample ((model0).observers.host d) x.row field)
      let queue : Carrier model0 a := .inl (queueRead model0 x.row field)
      let want := n ≤ l ∧ w = (Sum.inl (emitter model0 a x field) : Carrier model0 a ⊕ Node) ∧ word = resultWord u x field
      (Read P T (.inl host) w word ↔ want) ∧ (Read P T (.inl queue) w word ↔ want)

theorem comparison {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} (g : Resolved model0 p H Y) (k : Nat) :
    AtCut u fit h done p H Y k := by
  have fixed0 := g.strength.fixed
  have r := g.recorded
  exact ⟨flatten u fit h done fixed0 r k, minimalMixed u fit h done fixed0 r k,
    ownMixed u fit h done fixed0 r k,fun _ => together u fit h done fixed0 r,
    mixedSpectrum u fit h done fixed0 r k,fun _ => mixedQuery u fit h done g,
    fun _ ok edges _ => allWriters u fit h done fixed0 r ok edges⟩

structure Certified (a : Posting v) (f : Checks a → (model0).source.g.E)
    (X : Execution (Carrier model0 a) Nat) : Prop where
  call : UnifiedCall u fit h done a f X
  credit : CreditTimeline model0 a f X
  checked : ∀ k, AtCut u fit h done a f X k
  exception : ∀ d, Visit v d n → RawDifference u fit h done a f X

theorem certify {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} (g : Resolved model0 p H Y) : Certified u fit h done p H Y := by
  have base := linkCall u fit h done g
  exact ⟨base,creditTimeline g base.agreement,comparison u fit h done g,
    fun _ => mixedFailure u fit h done g.strength.fixed g.recorded⟩

#assert_proof_axioms comparison
#assert_proof_axioms certify
#print axioms certify
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
