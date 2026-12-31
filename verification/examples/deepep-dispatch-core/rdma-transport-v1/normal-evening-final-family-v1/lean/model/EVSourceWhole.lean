import EVSourceExact
import EVSourceCounter

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
set_option maxRecDepth 65536
set_option maxHeartbeats 2700000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {p : Posting v}

namespace SourcePackage

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "rank0" => W2.Full.rank fit h done cells0
local notation "ce" => EveningC.Reference.Event v n
local notation "b0" => channels u h done fit
local notation "product0" => W2PO.Sparse.product fit h done cells0
open SourceOrder


local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "base0" => W2PO.Sparse.front b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "br0" => W2PO.Sparse.bridge (InPlace.view base0 size0) cells0
local notation "frame0" => W2.Full.framed fit h done cells0

open SourceNative SourceVisit SourceCells

/-- Root for the very same chosen H and X. The two residual families
    are explicit inputs, independently of the execution cause relation.
    A selected visit witnesses failure if they are both omitted. -/
theorem atSource (fixed0 : OnGraph model0)
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) :
    SourceOrder model0 p F0 X ∧
    (∀ d, ∀ x : Visit v d n, Actions model0 p F0 X x ∧ Packet model0 p F0 X x) ∧
    (∀ k a b, (_root_.W2.Mask.execution X (Live model0 p k)).cause a b ↔
      Chain (SourceNative.Within u fit h done p F0 X.readsFrom k) a b) ∧
    (∀ Z, Consistent (added model0 p (Join.guarded u h.cold p n) F0) Z → Z.readsFrom = X.readsFrom →
      ((∀ a b, X.cause a b → Z.cause a b) ↔
        ∀ i j, SourceNative.Extra u fit h done i j → Z.cause (.inl i) (.inl j))) ∧
    (Eligible model0 p F0 X (leanest model0 p F0 X)) ∧
    (∀ d, ∀ x : Visit v d n, ∀ k, x.clock.copy < k → ¬ NativeAt model0 p F0 k) := by
  exact ⟨sourceOrder fixed0 g,fun _ x => ⟨actions fixed0 g x,SourceVisit.packet g x⟩,
    SourceNative.exactAt u fit h done fixed0 g,
    fun _ => SourceNative.minimal u fit h done fixed0 g,eligible g,
    fun _ x => SourceCells.gapAt u fit h done g x⟩

#assert_proof_axioms atSource
#assert_proof_axioms SourceClient.selectedGap
#print axioms atSource
end SourcePackage
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
