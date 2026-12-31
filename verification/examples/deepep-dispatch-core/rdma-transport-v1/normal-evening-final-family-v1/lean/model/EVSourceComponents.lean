import EVSourceOrigins
import EVSourceCells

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


open Reference (Parts Component)

def LocalPart (R : (model0).source.g.E → (model0).source.g.E → Prop) :=
  ∀ k : Component, Explains (Parts.family parts0 k)
    (fun a b => R (putBack u fit h done ⟨k,a⟩) (putBack u fit h done ⟨k,b⟩))

/-- The sparse ingress-to-put family is redundant once the two
    row-linked rails and the actual cell-buffer order are present. -/
theorem sparseViaRails {R : (model0).source.g.E → (model0).source.g.E → Prop}
    (po : ∀ e f, (model0).source.g.p.programOrder e f → R e f)
    (tr : ∀ e f i, R e f → R f i → R e i)
    (local0 : LocalPart u fit h done R) (rails : W2.Full.Rails product0 R) :
    Producers norm0 (fun a b => R (putBack u fit h done a) (putBack u fit h done b)) := by
  refine ⟨local0,?_⟩
  intro d r j byte f
  let view := (model0).placed.view size0
  have walk := DLayout.aligned (u.bytes d) (view.controls d).layout h.cold
    done.complete (view.controls d).votes
  obtain ⟨item,linked,_⟩ := DLayout.fromEvent (walk r) j
  let row : Direct.Row v d n := ⟨r,item,linked.actual⟩
  obtain ⟨front,back⟩ := rails d row j linked byte f f
  obtain ⟨clock,source⟩ := line h.cold row.actual
  let port : Channel.Port v n := ⟨d,⟨row,clock,source⟩,.work f⟩
  have mid := (SourceCells.cellOrder u fit h done
    ((cells0).write d row f) ((cells0).read d row f)).mp
    (port.physical (model0).source).1.earlier
  exact tr _ _ _ front (tr _ _ _ (po _ _ mid) back)

/-- All old causes are generated exactly by direct constraints,
    single-component input causes and row-linked rails. -/
theorem generatorIff {R : (model0).source.g.E → (model0).source.g.E → Prop}
    (closed0 : ClosedOver (model0).source.g R) :
    Explains (model0).source.g R ↔
      LocalPart u fit h done R ∧ W2.Full.Rails product0 R := by
  have shell : ClosedOver shell0 (fun a b => R ⟨false,a⟩ ⟨false,b⟩) := by
    refine ⟨fun a b e => closed0.po _ _ (.inl (.both e)),?_,fun _ _ _ => closed0.trans _ _ _⟩
    intro a b e
    exact closed0.sync _ _
      ⟨congrArg (fun r : (shell0).E => (⟨false,r⟩ : (model0).source.g.E)) e.1,
        e.2.1,e.2.2.1,e.2.2.2.1,.both e.2.2.2.2⟩
  have dev := bothHosts norm0 first0 last0 shell
  refine (originIff u fit h done R closed0.po closed0.trans).trans ?_
  exact ⟨fun h => ⟨(dev.mp h.1).1,h.2⟩,fun given =>
    ⟨dev.mpr (sparseViaRails u fit h done closed0.po closed0.trans given.1 given.2),given.2⟩⟩

#assert_proof_axioms sparseViaRails
#assert_proof_axioms generatorIff
#print axioms generatorIff
end SourceNative
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
