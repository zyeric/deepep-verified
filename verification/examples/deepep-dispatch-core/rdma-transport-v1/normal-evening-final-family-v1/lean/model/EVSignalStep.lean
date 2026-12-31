import EVSignalDevice
import EVSourceIsolation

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
/-- Read-free graph generators at any one program. A private address
can become a singleton at a restricted cut. -/
def Given {E A : Type} (P : Program E A Nat) (a b : E) :=
  P.programOrder a b ∨ PrivateSignal P a b

theorem fromGiven {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {a b : E} (ok : Consistent P X) (path : Chain (Given P) a b) : X.cause a b := by
  induction path with
  | edge edge => exact edge.elim ok.programOrderCausal (signalForced ok)
  | join _ _ l r => exact ok.causeTrans l r

theorem privateOnCut {E A : Type} {P : Program E A Nat} {s : E → Prop}
    {a b : E} (l : s a) (r : s b) (e : Given P a b) :
    Given (_root_.W2.Mask.program P s) a b :=
  e.imp (fun edge => ⟨l,r,edge⟩) (fun key => signalCut key l r)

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

/-- On the whole program, apart from direct PO and singleton signals,
the only primitives are successive nonempty layers and RowLink rails. -/
def Step (p : Posting v) (f : Checks p → (model0).source.g.E)
    (a b : Carrier model0 p) :=
  Given (added model0 p (Join.guarded u h.cold p n) f) a b ∨
    ∃ i j, a = .inl i ∧ b = .inl j ∧ Small u fit h done i j

theorem stepEdge {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p H Y) {a b : Carrier model0 p}
    (edge : Step u fit h done p H a b) : Y.cause a b := by
  rcases edge with key|⟨i,j,rfl,rfl,e⟩
  · exact key.elim g.actual.valid.programOrderCausal (signalForced (P := (added model0 p (Join.guarded u h.cold p n) H)) (X := Y) g.actual.valid)
  exact (g.actual.physical _ _).mpr (holds u fit h done (SourceNative.subset u fit h done e))

theorem stepSound {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p H Y) {a b : Carrier model0 p}
    (path : Chain (Step u fit h done p H) a b) : Y.cause a b := by
  induction path with
  | edge e => exact stepEdge u fit h done g e
  | join _ _ l r => exact g.actual.valid.causeTrans l r

#assert_proof_axioms fromGiven
#assert_proof_axioms privateOnCut
#assert_proof_axioms stepEdge
#assert_proof_axioms stepSound
#print axioms stepSound
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
