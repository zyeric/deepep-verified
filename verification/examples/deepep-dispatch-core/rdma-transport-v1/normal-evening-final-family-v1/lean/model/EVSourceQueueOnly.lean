import EVSourceCutNeed
import EVSourceSeparation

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

namespace SourceQueue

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

open SourceCells SourceNative

/-- Preserve all causes except crossings from a device/host tag into a
    non-device tag at or before a true cell. In particular both endpoints
    of every queue edge, and all original put targets, are preserved. -/
def Across (p : Posting v) (X : Execution (Carrier model0 p) Nat) (a b : Carrier model0 p) :=
  X.cause a b ∧ (Outer u fit h done p a → ∀ f : ce,
    b = .inl ⟨true,f⟩ ∨ X.cause b (.inl ⟨true,f⟩) → Outer u fit h done p b)

def kept (p : Posting v) (X : Execution (Carrier model0 p) Nat) :=
  Prune.withOrder X (Across u fit h done p X)

theorem eligibleQueue 
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) :
    Eligible model0 p F0 X (kept u fit h done p X) := by
  have earlier : ∀ a b c, X.cause a b → (b = c ∨ X.cause b c) → X.cause a c := by
    rintro a b c ab (rfl|bc)
    · exact ab
    exact g.actual.valid.causeTrans ab bc
  have tr : ∀ a b c, Across u fit h done p X a b → Across u fit h done p X b c →
      Across u fit h done p X a c := by
    intro a b c left right
    exact ⟨g.actual.valid.causeTrans left.1 right.1,fun tag f last0 =>
      right.2 (left.2 tag f (.inr (earlier _ _ _ right.1 last0))) f last0⟩
  have ok : Consistent (added model0 p (Join.guarded u h.cold p n) F0) (kept u fit h done p X) := by
    apply Prune.weaken g.actual.valid (fun _ _ e => e.1) tr
    intro a b step
    have edge : X.cause a b := Prune.forced g.actual.valid (step.elim Prune.Path.po Prune.Path.sync)
    exact ⟨edge, fun outer _ last =>
      SourceCells.confined u fit h done g outer (earlier _ _ _ edge last) step⟩
  exact ⟨ok,rfl,rfl,rfl,fun k => ⟨fun _ _ e => g.past _ _ _ e.1,
    SourceReads.validAt g ok rfl k⟩⟩

theorem clocks 
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) {i j : (model0).source.g.E}
    (edge : Queue u fit h done i j) :
    (kept u fit h done p X).cause (.inl i) (.inl j) := by
  refine ⟨(g.actual.physical i j).mpr (holds u fit h done (.inl edge)),?_⟩
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := edge
  exact fun _ _ _ => rfl

theorem noEntryWithClocks (p : Posting v) (X : Execution (Carrier model0 p) Nat)
    (f : ce) {l : Carrier model0 p} (start : Outer u fit h done p l) :
    ¬ (kept u fit h done p X).cause l (.inl ⟨true,f⟩) :=
  fun ca => (by decide : true ≠ false) (ca.2 start f (.inl rfl))

#assert_proof_axioms eligibleQueue
#assert_proof_axioms clocks
#assert_proof_axioms noEntryWithClocks
#print axioms eligibleQueue
end SourceQueue
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
