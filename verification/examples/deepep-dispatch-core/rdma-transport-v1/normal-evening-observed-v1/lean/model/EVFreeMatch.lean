import EVMixedQuery
import EVCanonFreeWriter
import EVFreeValue
import EVFreeOrder

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 890000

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

local notation "dataP" f:arg l:arg => cutP (WireBridge.base model0 p f) (Live model0 p l)
local notation "visible0" => Joined model0 p (Exposed u fit h done)

theorem freeMatch {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (ok : Consistent (dataP H k) Z)
    {i : Event p} {r : Carrier model0 p} (hit : Match model0 p i r)
    (rd : (dataP H k).access r = .read) :
    Z.readsFrom r = Y.readsFrom r ∧ Z.readValue r = Y.readValue r ∧ Z.cause (Y.readsFrom r) r := by
  obtain ⟨live,read⟩ := _root_.W2.Mask.rd.mp rd
  apply forcedByOrder fixed0 g ok (fun left right pair => conflictCause g ok left right pair.2 pair.1)
    hit live read
  have src := (sourceAlternative g hit read).1
  have typ := g.actual.valid.rfIsWrite read
  have old := (label (Join.guarded u h.cold p n) H src).trans typ
  obtain ⟨e,eq,img,_⟩ := writes H g.run src old
  rw [eq] at typ ⊢
  intro w wr addr
  cases w with
  | inr y =>
    change Access.read = .write at wr
    contradiction
  | inl a =>
    by_cases init : (model0).source.g.p.initializes a
    · exact .inr ⟨init,imageWriteRegular (z := model0) img typ⟩
    obtain ⟨j,other⟩ := canonicalWriterCovered u fit h done p img typ a wr addr init
    exact .inl ⟨j,other⟩

/-- The word, writer and its order are fixed at every live logical
read of the unmodified mixed program. Control words remain unspecified. -/
theorem freeLogical {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (ok : Consistent (joinedP H k) T)
    {i : Event p} {r : Carrier model0 p} (hit : Match model0 p i r)
    (rd : (joinedP H k).access (.inl r) = .read) :
    Read (joinedP H k) T (.inl r) (.inl (Y.readsFrom r)) (Y.readValue r) := by
  obtain ⟨src,val,prior⟩ := freeMatch u fit h done fixed0 g (WireBridge.projectAt ok) hit rd
  exact (WireBridge.readProjected ok _ _ _).mpr (EveningC.readOf
    (WireBridge.projectAt ok) rd prior src val)

#assert_proof_axioms freeMatch
#assert_proof_axioms freeLogical
#print axioms freeLogical
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
