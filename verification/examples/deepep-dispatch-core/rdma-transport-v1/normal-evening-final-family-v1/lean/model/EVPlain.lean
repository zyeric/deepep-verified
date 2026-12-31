import EVNativeSerial

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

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

open Reference (Parts)
local notation "parts0" => Original.parts b0 (Entrance.run b0)
private theorem plainPacking {a : CommVerify.DeepEP.Normal.Chain.Channel}
    {h0 : a.Valid} {c : D} {p q : a.Packing} (eq : p = q) (j : a.Joint h0 c p)
    (plain : ∀ s i, ¬ (j.flow.graph s).p.acquire i) :
    ∀ s i, ¬ ((Original.changePack eq j).flow.graph s).p.acquire i := by
  cases eq
  exact plain

theorem plainNative {i : (model0).source.g.E} (a : ¬ Exposed u fit h done i) :
    ¬ (model0).source.g.p.acquire i := by
  obtain ⟨d, c, s, x, rfl⟩ := (unexposed u fit h done i).mp a
  change ¬ (Parts.family parts0 (.ingress d c s)).p.acquire x
  exact plainPacking (Original.packing b0 d c) (((Entrance.run b0) d).run c)
    (fun _ _ impossible => impossible) s x

#assert_proof_axioms plainNative
#print axioms plainNative
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
