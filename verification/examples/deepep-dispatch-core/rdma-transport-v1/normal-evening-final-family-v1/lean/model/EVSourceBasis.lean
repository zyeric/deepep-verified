import EVSourceClock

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

open CommVerify.DeepEP.Normal (Q)

/-- No supplied execution order occurs in this definition. The frame
    uses RowLink and actual endpoint names. The queue uses the chosen
    credit plan's explicit two-coordinate serial reference clock. -/
def Queue (e f : (model0).source.g.E) :=
  ∃ d c r, ∃ i j : Q.Ev ((Consumer.plan b0 d).q c r), (clockOf u fit h done d c r).lt i j ∧
    e = putBack u fit h done ⟨.queue d c r,i⟩ ∧ f = putBack u fit h done ⟨.queue d c r,j⟩

def Extra (e f : (model0).source.g.E) :=
  Queue u fit h done e f ∨ (frame0).edge e f

theorem extraIff {R : (model0).source.g.E → (model0).source.g.E → Prop}
    (closed0 : ClosedOver (model0).source.g R) :
    Explains (model0).source.g R ↔ ∀ e f, Extra u fit h done e f → R e f := by
  refine (generatorIff u fit h done closed0).trans ?_
  constructor
  · rintro ⟨local0,rails⟩ i j (⟨d,c,r,a,b,x,rfl,rfl⟩|outer)
    · exact (localIff u fit h done R).mp local0 d c r a b x
    exact (W2.Full.exactEdges fit h done cells0 R).mpr rails _ _ outer
  intro all
  exact ⟨(localIff u fit h done R).mpr (fun d c r a b x =>
      all _ _ (.inl ⟨d,c,r,a,b,x,rfl,rfl⟩)),
    (W2.Full.exactEdges fit h done cells0 R).mp (fun e f edge => all e f (.inr edge))⟩

theorem holds {e f : (model0).source.g.E} (edge : Extra u fit h done e f) :
    (model0).source.g.x.cause e f := by
  have ok := (model0).source.g.ok
  have base : ClosedOver (model0).source.g (model0).source.g.x.cause :=
    ⟨fun _ _ => ok.programOrderCausal,fun _ _ s => Prune.forced ok (.sync s),
      fun _ _ _ => ok.causeTrans⟩
  exact (extraIff u fit h done base).mp (fun _ _ c => c) _ _ edge

theorem projected
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) {R : Carrier model0 p → Carrier model0 p → Prop}
    (po : ∀ a b, ((added model0 p (Join.guarded u h.cold p n) F0)).programOrder a b → R a b)
    (sync : ∀ a b, Prune.Sync (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom a b → R a b)
    (tr : ∀ a b c, R a b → R b c → R a c) :
    ClosedOver (model0).source.g (fun e f => R (.inl e) (.inl f)) := by
  refine ⟨fun _ _ h => po _ _ (.inl h),?_,fun _ _ _ => tr _ _ _⟩
  intro i j edge
  exact sync _ _ ((syncAt g (.inl i) (.inl j)).mpr edge)

/-- Complete universal comparison on the augmented graph reduced to the
    two named families. The comparison relation may be strictly weaker
    than X, and need not initially contain any input cause. -/
theorem transfer (fixed0 : OnGraph model0)
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X)
    {R : Carrier model0 p → Carrier model0 p → Prop}
    (po : ∀ a b, ((added model0 p (Join.guarded u h.cold p n) F0)).programOrder a b → R a b)
    (sync : ∀ a b, Prune.Sync (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom a b → R a b)
    (tr : ∀ a b c, R a b → R b c → R a c) :
    (∀ a b, X.cause a b → R a b) ↔
      ∀ e f, Extra u fit h done e f → R (.inl e) (.inl f) := by
  constructor
  · exact fun all e f edge => all _ _ ((g.actual.physical _ _).mpr (holds u fit h done edge))
  intro haveExtra a b ca
  have old := (extraIff u fit h done (projected u fit h done g po sync tr)).mpr haveExtra
  have path := explain fixed0 g ((g.full n).mpr (Nat.le_refl _) _) ca
  clear ca
  induction path with
  | @edge i j step =>
    rcases step.2.2 with ins|given
    · exact po _ _ (.inr ins)
    cases i <;> cases j
    · exact old _ _ given
    all_goals exact False.elim given
  | join _ _ l r => exact tr _ _ _ l r

#assert_proof_axioms extraIff
#assert_proof_axioms holds
#assert_proof_axioms projected
#assert_proof_axioms transfer
#print axioms transfer
end SourceNative
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
