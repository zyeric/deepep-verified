import EVSourceNative
import EVSourceSparse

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

namespace SourceNative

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

local notation "parts0" => Original.parts b0 (Entrance.run b0)
local notation "norm0" => Original.normalized b0 (Entrance.run b0) (standard b0)
local notation "initial0" => W2PO.Sparse.initial b0 (Entrance.run b0) size0 (standard b0) (calls b0)
local notation "first0" => DeviceView.inventory end0 initial0 0
local notation "last0" => DeviceView.inventory end0 (DeviceView.add end0 initial0 0) 1
local notation "sparse0" => W2PO.Sparse.sparse norm0

def putBack (a : (sparse0).graph.E) : (model0).source.g.E := ⟨false,.keep (.keep a)⟩

theorem oldOnShell
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) :
    ClosedOver shell0
      (fun i j => Prune.Path (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom (.inl ⟨false,i⟩) (.inl ⟨false,j⟩)) := by
  refine ⟨fun i j e => .po (.inl (.inl (.both e))),?_,fun _ _ _ => Prune.Path.step⟩
  intro i j e
  exact .sync ⟨(g.actual.physicalData ⟨false,j⟩).1.trans
      (congrArg (fun r : (shell0).E => Sum.inl (⟨false,r⟩ : (model0).source.g.E)) e.1),
    e.2.1,e.2.2.1,e.2.2.2.1,.both e.2.2.2.2⟩

/-- All of the required orders in both appended host layers follow
    from the retained PO and their actual release/acquire signal. -/
theorem deviceIff
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) :
    let req := fun e f => Prune.Path (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom (.inl e) (.inl f)
    DevicePart u fit h done req ↔
      Producers norm0 (fun a b => req (putBack u fit h done a) (putBack u fit h done b)) := by
  intro req
  exact bothHosts norm0 first0 last0 (oldOnShell u fit h done g)

theorem fullIff (fixed0 : OnGraph model0)
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) :
    let req := fun e f => Prune.Path (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom (.inl e) (.inl f)
    (∀ Z, Consistent (added model0 p (Join.guarded u h.cold p n) F0) Z → Z.readsFrom = X.readsFrom →
      ∀ a b, X.cause a b → Z.cause a b) ↔
        Producers norm0 (fun a b => req (putBack u fit h done a) (putBack u fit h done b)) ∧
        W2.Full.Rails product0 req := by
  intro req
  exact (residual u fit h done fixed0 g).trans
    (and_congr (deviceIff u fit h done g) Iff.rfl)

#assert_proof_axioms oldOnShell
#assert_proof_axioms deviceIff
#assert_proof_axioms fullIff
#print axioms fullIff
end SourceNative
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
