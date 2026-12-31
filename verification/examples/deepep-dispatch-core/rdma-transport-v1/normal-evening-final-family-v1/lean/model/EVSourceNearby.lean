import EVSourceExact
import EVSourceTick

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
open SourceTick (Next viaNext)

def Neighbor (e f : (model0).source.g.E) :=
  ∃ d c r, ∃ i j : Q.Ev ((Consumer.plan b0 d).q c r), Next (clockOf u fit h done d c r) i j ∧
    e = putBack u fit h done ⟨.queue d c r,i⟩ ∧ f = putBack u fit h done ⟨.queue d c r,j⟩

def Small (e f : (model0).source.g.E) :=
  Neighbor u fit h done e f ∨ (frame0).edge e f

theorem subset {e f : (model0).source.g.E} (pair : Small u fit h done e f) :
    Extra u fit h done e f := by
  rcases pair with ⟨d,c,r,i,j,near,m,n0⟩|edge
  · exact .inl ⟨d,c,r,i,j,near.1,m,n0⟩
  exact .inr edge

theorem stretch {R : (model0).source.g.E → (model0).source.g.E → Prop}
    (tr : ∀ a b c, R a b → R b c → R a c) (near : ∀ e f, Small u fit h done e f → R e f) :
    ∀ e f, Extra u fit h done e f → R e f := by
  rintro _ _ (⟨d,c,r,i,j,edge,rfl,rfl⟩|rail)
  · let locate (i : Q.Ev ((Consumer.plan b0 d).q c r)) :=
      putBack u fit h done ⟨.queue d c r,i⟩
    exact viaNext (clockOf u fit h done d c r) (rel := fun a b => R (locate a) (locate b))
      (fun _ _ _ => tr _ _ _) (fun a b x => near _ _ (.inl ⟨d,c,r,a,b,x,rfl,rfl⟩)) i j edge
  exact near _ _ (.inr rail)

/-- A residual edge has actual endpoint names. It is never a PO/sync
    consequence at this RF. This is a generating set, possibly redundant
    in the presence of other residual edges. -/
def Need (p : Posting v) (F0 : Checks p → (model0).source.g.E)
    (rf : Carrier model0 p → Carrier model0 p) (i j : (model0).source.g.E) :=
  Small u fit h done i j ∧ ¬ Prune.Path (added model0 p (Join.guarded u h.cold p n) F0) rf (.inl i) (.inl j)

theorem allNeeded (fixed0 : OnGraph model0)
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X)
    {Z : Execution (Carrier model0 p) Nat} (ok : Consistent (added model0 p (Join.guarded u h.cold p n) F0) Z)
    (rf : Z.readsFrom = X.readsFrom) :
    (∀ a b, X.cause a b → Z.cause a b) ↔
      ∀ i j, Need u fit h done p F0 X.readsFrom i j → Z.cause (.inl i) (.inl j) := by
  refine (minimal u fit h done fixed0 g ok rf).trans ⟨?_,?_⟩
  · exact fun all i j e => all i j (subset u fit h done e.1)
  intro need
  apply stretch u fit h done (R := fun i j => Z.cause (.inl i) (.inl j))
    (fun _ _ _ => ok.causeTrans)
  intro i j edge
  by_cases path : Prune.Path (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom (.inl i) (.inl j)
  · rw [← rf] at path
    exact Prune.forced ok path
  exact need i j ⟨edge,path⟩

#assert_proof_axioms subset
#assert_proof_axioms stretch
#assert_proof_axioms allNeeded
#print axioms allNeeded
end SourceNative
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
