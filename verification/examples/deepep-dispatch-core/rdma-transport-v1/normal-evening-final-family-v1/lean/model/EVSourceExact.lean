import EVSourceBasis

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

/-- An origin relation stated without any given execution.cause.
    The only variable observation of the comparison run is RF. -/
def Basis (p : Posting v) (F0 : Checks p → (model0).source.g.E)
    (rf : Carrier model0 p → Carrier model0 p) (a b : Carrier model0 p) :=
  let P := added model0 p (Join.guarded u h.cold p n) F0
  P.programOrder a b ∨ Prune.Sync P rf a b ∨
    ∃ i j, a = .inl i ∧ b = .inl j ∧ Extra u fit h done i j

def Within (p : Posting v) (F0 : Checks p → (model0).source.g.E)
    (rf : Carrier model0 p → Carrier model0 p) (k : Nat) (a b : Carrier model0 p) :=
  Live model0 p k a ∧ Live model0 p k b ∧ Basis u fit h done p F0 rf a b

theorem actualStep
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) {a b : Carrier model0 p}
    (edge : Basis u fit h done p F0 X.readsFrom a b) : X.cause a b := by
  rcases edge with po|sync|⟨i,j,rfl,rfl,extra⟩
  · exact g.actual.valid.programOrderCausal po
  · exact Prune.forced g.actual.valid (.sync sync)
  exact (g.actual.physical _ _).mpr (holds u fit h done extra)

theorem supported
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) {a b : Carrier model0 p}
    (path : Chain (Basis u fit h done p F0 X.readsFrom) a b) : X.cause a b := by
  induction path with
  | edge e => exact actualStep u fit h done g e
  | join _ _ l r => exact g.actual.valid.causeTrans l r

theorem exactOrder (fixed0 : OnGraph model0)
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) (a b : Carrier model0 p) :
    X.cause a b ↔ Chain (Basis u fit h done p F0 X.readsFrom) a b := by
  refine ⟨?_,supported u fit h done g⟩
  have all := (SourceNative.transfer u fit h done fixed0 g
    (R := Chain (Basis u fit h done p F0 X.readsFrom))
    (fun _ _ po => .edge (.inl po)) (fun _ _ sync => .edge (.inr (.inl sync)))
    (fun _ _ _ => Chain.join)).mpr (fun i j x => .edge (.inr (.inr ⟨i,j,rfl,rfl,x⟩)))
  exact all a b

theorem exactAt (fixed0 : OnGraph model0)
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) (k : Nat) (a b : Carrier model0 p) :
    (_root_.W2.Mask.execution X (Live model0 p k)).cause a b ↔
      Chain (Within u fit h done p F0 X.readsFrom k) a b := by
  constructor
  · intro hit
    have right := hit.2.1
    have path := (SourceNative.exactOrder u fit h done fixed0 g a b).mp hit.2.2
    clear hit
    induction path with
    | edge e =>
      exact .edge ⟨g.past _ _ _ (actualStep u fit h done g e) right,right,e⟩
    | join _ tail l r =>
      exact .join (l (g.past _ _ _ (supported u fit h done g tail) right)) (r right)
  · intro path
    induction path with
    | edge e => exact ⟨e.1,e.2.1,actualStep u fit h done g e.2.2⟩
    | join _ _ l r => exact (g.actual.restriction k).causeTrans l r

theorem minimal (fixed0 : OnGraph model0)
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X)
    {Z : Execution (Carrier model0 p) Nat}
    (ok : Consistent (added model0 p (Join.guarded u h.cold p n) F0) Z) (rf : Z.readsFrom = X.readsFrom) :
    (∀ a b, X.cause a b → Z.cause a b) ↔
      ∀ i j, Extra u fit h done i j → Z.cause (.inl i) (.inl j) := by
  refine SourceNative.transfer u fit h done fixed0 g (fun _ _ => ok.programOrderCausal) ?_
    (fun _ _ _ => ok.causeTrans)
  intro a b edge
  rw [← rf] at edge
  exact Prune.forced ok (.sync edge)

#assert_proof_axioms actualStep
#assert_proof_axioms supported
#assert_proof_axioms exactOrder
#assert_proof_axioms exactAt
#assert_proof_axioms minimal
#print axioms exactAt
end SourceNative
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
