import EVSourceNearby
import EVSourceVariant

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

/-- Exactly the checks needed at a cut of a comparison execution with
    the original RF. Neither Recorded nor past-closure is required of Z. -/
theorem allAt (fixed0 : OnGraph model0)
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X)
    {Z : Execution (Carrier model0 p) Nat} (ok : Consistent (added model0 p (Join.guarded u h.cold p n) F0) Z)
    (rf : Z.readsFrom = X.readsFrom) (k : Nat) :
    (∀ a b, (_root_.W2.Mask.execution X (Live model0 p k)).cause a b →
      (_root_.W2.Mask.execution Z (Live model0 p k)).cause a b) ↔
    (∀ i j, Live model0 p k (.inl j) → Need u fit h done p F0 X.readsFrom i j →
      Z.cause (.inl i) (.inl j)) := by
  constructor
  · intro all i j live need
    have orig := (g.actual.physical i j).mpr (holds u fit h done (subset u fit h done need.1))
    exact (all _ _ ⟨g.past _ _ _ orig live,live,orig⟩).2.2
  intro haveNeed
  let R := fun a b => X.cause a b ∧ (Live model0 p k b → Z.cause a b)
  have tr : ∀ a b c, R a b → R b c → R a c := by
    intro a b c first last
    exact ⟨g.actual.valid.causeTrans first.1 last.1,fun live =>
      ok.causeTrans (first.2 (g.past _ _ _ last.1 live)) (last.2 live)⟩
  have po : ∀ a b, ((added model0 p (Join.guarded u h.cold p n) F0)).programOrder a b → R a b :=
    fun _ _ edge => ⟨g.actual.valid.programOrderCausal edge,fun _ => ok.programOrderCausal edge⟩
  have sync : ∀ a b, Prune.Sync (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom a b → R a b := by
    intro a b e
    refine ⟨Prune.forced g.actual.valid (.sync e),fun _ => ?_⟩
    rw [← rf] at e
    exact Prune.forced ok (.sync e)
  have short : ∀ i j, Small u fit h done i j → R (.inl i) (.inl j) := by
    intro i j edge
    refine ⟨(g.actual.physical i j).mpr (holds u fit h done (subset u fit h done edge)),?_⟩
    intro live
    by_cases path : Prune.Path (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom (.inl i) (.inl j)
    · rw [← rf] at path
      exact Prune.forced ok path
    exact haveNeed i j live ⟨edge,path⟩
  have all := (SourceNative.transfer u fit h done fixed0 g po sync tr).mpr
    (stretch u fit h done (R := fun i j => R (.inl i) (.inl j))
      (fun _ _ _ => tr _ _ _) short)
  exact fun a b hit => ⟨hit.1,hit.2.1,(all a b hit.2.2).2 hit.2.1⟩

#assert_proof_axioms allAt
#print axioms allAt
end SourceNative
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
