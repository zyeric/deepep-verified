import NWExit
import NWGap

/-! The two directions of the actual RowLink have different calendars.
All ingress bytes are needed at fill. Queue puts on the other side
trigger their own obligations when they actually enter the given cut. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F Q)
open Reference (Parts)
open SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v} {d : D}


variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "parts0" => Original.parts b0 (Entrance.run b0)
local notation "sparse0" => W2PO.Sparse.sparse (Original.normalized b0 (Entrance.run b0) (standard b0))
local notation "initial0" => W2PO.Sparse.initial b0 (Entrance.run b0) size0 (standard b0) (calls b0)
local notation "first0" => DeviceView.inventory end0 initial0 0
local notation "last0" => DeviceView.inventory end0 (DeviceView.add end0 initial0 0) 1
local notation "frame0" => W2.Full.framed fit h done cells0
local notation "base0" f:arg => added model0 p (Join.guarded u h.cold p n) f
local notation "dataP" f:arg => _root_.W2.Mask.program (base0 f) (Live model0 p k)
variable {c : D} {r : R}

theorem linkedExitNeeded {H : Checks p → (model0).source.g.E}
    {Y : Execution (Carrier model0 p) Nat} (g : Join.Recorded model0 p H Y)
    (x : Visit v d n) (j : (Consumer.plan b0 d).Event x.row.r)
    (link : DLayout.RowLink v n d x.row.r (Consumer.plan b0 d) x.row.item j)
    (f t : F) :
    let a := (model0).source.read d x.row f
    let b := ((model0).placed.received d).ev j.1 x.row.r (.put j.2 t)
    (Needed u fit h done p H k a b ↔ Live model0 p k (.inl b)) ∧
      (Live model0 p k (.inl b) → x.clock.copy < k) := by
  intro a b
  have rail : (frame0).edge a b :=
    ((W2.Full.exactEdges fit h done cells0 (frame0).edge).mp
      (fun _ _ e => e) d x.row j link 0 f t).2
  have prior0 : Y.cause (.inl a) (.inl b) :=
    (g.actual.physical _ _).mpr (holds u fit h done (.inr rail))
  have back := g.past k (.inl a) (.inl b) prior0
  refine ⟨⟨fun need => need.2.1,fun hit => ⟨back hit,hit,.inr rail,?_⟩⟩,?_⟩
  · exact noGivenAtPut u fit h done (d := d) (c := j.1) (r := x.row.r) j.2 t
  exact fun hit => ((g.visits d x).dates (.pull f) k).mp (back hit)

theorem bothNeeded {H : Checks p → (model0).source.g.E}
    {Y : Execution (Carrier model0 p) Nat} (g : Join.Recorded model0 p H Y)
    (x : Visit v d n) (j : (Consumer.plan b0 d).Event x.row.r)
    (link : DLayout.RowLink v n d x.row.r (Consumer.plan b0 d) x.row.item j)
    (byte : Fin 1584) (f t : F) :
    let ingress := ((model0).placed.received d).ingress j byte
    let fill := (model0).source.write d x.row f
    let cell := (model0).source.read d x.row f
    let put := ((model0).placed.received d).ev j.1 x.row.r (.put j.2 t)
    (Needed u fit h done p H k ingress fill ↔ x.clock.copy < k) ∧
      (Needed u fit h done p H k cell put ↔ Live model0 p k (.inl put)) ∧
      (Needed u fit h done p H k cell put → Needed u fit h done p H k ingress fill) := by
  intro ingress fill cell put
  have entry := linkedIngressNeeded u fit h done (k := k) g x j link byte f
  have leave := linkedExitNeeded u fit h done (k := k) g x j link f t
  exact ⟨entry,leave.1,fun e => entry.mpr (leave.2 (leave.1.mp e))⟩

#assert_proof_axioms linkedExitNeeded
#assert_proof_axioms bothNeeded
#print axioms bothNeeded
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
