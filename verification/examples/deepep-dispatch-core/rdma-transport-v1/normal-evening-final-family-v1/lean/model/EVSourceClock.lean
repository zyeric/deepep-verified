import EVSourceComponents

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


open CommVerify.DeepEP.Normal (Q)
open Reference (Parts)

theorem quietPacking {a : CommVerify.DeepEP.Normal.Chain.Channel}
    {h0 : a.Valid} {c : D} {p q : a.Packing} (eq : p = q) (j : a.Joint h0 c p)
    (quiet : ∀ s i k, ¬ (j.flow.graph s).x.cause i k) :
    ∀ s i k, ¬ ((Original.changePack eq j).flow.graph s).x.cause i k := by
  cases eq
  exact quiet

theorem ingressEmpty (d c s : D) :
    ∀ a b, ¬ (Parts.family parts0 (.ingress d c s)).x.cause a b :=
  quietPacking (Original.packing b0 d c) (((Entrance.run b0) d).run c)
    (fun _ _ _ h => h) s

/-- The local order used here is the actual reference clock of the selected
    credit plan, not an assumed happens-before relation on a device. -/
noncomputable def clockOf (d c : D) (r : R) :=
  let route := (((b0 d).plan.valid c).route r)
  Q.Credit.plan (Q.Record.valid route.sample.1) route.sample.2.2

theorem queueIff (d c : D) (r : R) (i j : Q.Ev ((Consumer.plan b0 d).q c r)) :
    (Parts.family parts0 (.queue d c r)).x.cause i j ↔
      (clockOf u fit h done d c r).lt i j := by
  have same := (Original.keep (Original.packing b0 d c)
    (((Entrance.run b0) d).run c)).2.2
  change ((Original.changePack (Original.packing b0 d c) (((Entrance.run b0) d).run c)).e r).cause i j ↔ _
  rw [same]
  rfl

def QueuePart (rel : (model0).source.g.E → (model0).source.g.E → Prop) :=
  ∀ d c r, ∀ i j : Q.Ev ((Consumer.plan b0 d).q c r), (clockOf u fit h done d c r).lt i j →
    rel (putBack u fit h done ⟨.queue d c r,i⟩) (putBack u fit h done ⟨.queue d c r,j⟩)

theorem localIff (rel : (model0).source.g.E → (model0).source.g.E → Prop) :
    LocalPart u fit h done rel ↔ QueuePart u fit h done rel := by
  constructor
  · exact fun all d c r i j edge => all (.queue d c r) _ _ ((queueIff u fit h done d c r i j).mpr edge)
  intro queue k a b edge
  cases k with
  | ingress d c s => exact False.elim (ingressEmpty u fit h done d c s _ _ edge)
  | queue d c r => exact queue d c r _ _ ((queueIff u fit h done d c r a b).mp edge)

#assert_proof_axioms quietPacking
#assert_proof_axioms ingressEmpty
#assert_proof_axioms queueIff
#assert_proof_axioms localIff
#print axioms localIff
end SourceNative
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
