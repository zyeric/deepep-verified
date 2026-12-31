import EVSignalCover

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 470000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "norm0" => Original.normalized b0 (Entrance.run b0) (standard b0)
local notation "initial0" => W2PO.Sparse.initial b0 (Entrance.run b0) size0 (standard b0) (calls b0)
local notation "first0" => DeviceView.inventory end0 initial0 0
local notation "last0" => DeviceView.inventory end0 (DeviceView.add end0 initial0 0) 1
local notation "sparse0" => W2PO.Sparse.sparse norm0

local notation "msk" => Live model0 p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution
theorem structural {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (a b : Carrier model0 p) :
    Y.cause a b ↔ Chain (Step u fit h done p H) a b := by
  refine ⟨?_,stepSound u fit h done g⟩
  refine generated u fit h done fixed0 g
    (R := Chain (Step u fit h done p H)) ?_ ?_ a b
  · exact ⟨fun _ _ e => .edge (.inl (.inl e)),fun _ _ e => .edge (.inl (.inr e)),
      fun _ _ _ => Chain.join⟩
  exact fun i j e => .edge (.inr ⟨i,j,rfl,rfl,e⟩)

#assert_proof_axioms structural
#print axioms structural
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
