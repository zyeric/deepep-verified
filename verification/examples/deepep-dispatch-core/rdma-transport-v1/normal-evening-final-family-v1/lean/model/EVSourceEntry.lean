import EVSourceCells

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {p : Posting v}

namespace SourceCells

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "rank0" => W2.Full.rank fit h done cells0
local notation "ce" => EveningC.Reference.Event v n
local notation "b0" => channels u h done fit
local notation "product0" => W2PO.Sparse.product fit h done cells0
open SourceOrder


/-- Entries tagged false lie in the device and host components.
    The inserted checks are separate logical reads. -/
def Outer (p : Posting v) : Carrier model0 p → Prop
  | .inl e => e.1 = false
  | .inr _ => False

theorem isolated {e : (model0).source.g.E} {i : Event p} {f : ce} (tag : e.1 = false)
    (prior0 : (model0).source.g.x.cause e ⟨true,f⟩) :
    ¬ Channel.Image p (model0).source i e := by
  intro m
  exact (by decide : ¬ 2 ≤ 1)
    (Nat.le_trans (notEarly u fit h done tag m) (rises u fit h done prior0))

theorem confined
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) {f : ce}
    {l r : Carrier model0 p} (first : Outer u fit h done p l)
    (prior0 : X.cause l (.inl ⟨true,f⟩))
    (step : ((added model0 p (Join.guarded u h.cold p n) F0)).programOrder l r ∨ Prune.Sync (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom l r) :
    Outer u fit h done p r := by
  cases l with
  | inr x => exact False.elim first
  | inl e =>
    rcases step with (native0|⟨i,j,left,_⟩)|sync
    · cases r with
      | inl s => exact stays u fit h done first native0
      | inr y => exact False.elim native0
    · exact False.elim (isolated u fit h done (p := p) (i := i) first
        ((g.actual.physical _ _).mp prior0) left)
    cases r with
    | inr y => exact False.elim sync.2.2.2.1
    | inl s =>
      have eq := sync.1
      rw [(g.actual.physicalData s).1] at eq
      have same : (model0).source.g.x.readsFrom s = e := Sum.inl.inj eq
      subst e
      exact first

theorem barrier {E A : Type} {P : Program E A Nat} {Z : Execution E Nat}
    (ok : Consistent P Z) (outer : E → Prop) (target : E)
    (kept : ∀ a b, outer a → Z.cause a target →
      P.programOrder a b ∨ Prune.Sync P Z.readsFrom a b → outer b)
    {x y : E} (path : Prune.Path P Z.readsFrom x y) (tag : outer x)
    (end0 : y = target ∨ Z.cause y target) : outer y := by
  have earlier : ∀ a b, Z.cause a b → (b = target ∨ Z.cause b target) → Z.cause a target := by
    rintro a b ab (rfl|bc)
    · exact ab
    exact ok.causeTrans ab bc
  induction path with
  | po e => exact kept _ _ tag (earlier _ _ (ok.programOrderCausal e) end0) (.inl e)
  | sync e => exact kept _ _ tag (earlier _ _ (Prune.forced ok (.sync e)) end0) (.inr e)
  | step _ tail left right =>
    exact right (left tag (.inr (earlier _ _ (Prune.forced ok tail) end0))) end0

theorem noEntry
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) (f : ce)
    {l : Carrier model0 p} (first : Outer u fit h done p l) :
    ¬ Prune.Path (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom l (.inl ⟨true,f⟩) := by
  intro path
  exact (by decide : true ≠ false) (barrier g.actual.valid (Outer u fit h done p)
    (.inl ⟨true,f⟩) (fun _ _ => confined u fit h done g) path first (.inl rfl))

#assert_proof_axioms barrier
#assert_proof_axioms isolated
#assert_proof_axioms confined
#assert_proof_axioms noEntry
#print axioms noEntry
end SourceCells
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
