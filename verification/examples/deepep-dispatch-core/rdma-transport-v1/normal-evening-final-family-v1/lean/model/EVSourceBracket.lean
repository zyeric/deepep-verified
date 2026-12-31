import EVSourceEntry

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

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


/-- Work on the actual selected ingress byte and the actual fill event.
    All 1584 source byte positions occur here, including padding. -/
theorem ingress
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X)
    {d : D} (x : Visit v d n) (j : (Consumer.plan b0 d).Event x.row.r)
    (linked : DLayout.RowLink v n d x.row.r (Consumer.plan b0 d) x.row.item j)
    (byte : Fin 1584) (f : F) :
    let a : Carrier model0 p := .inl (((model0).placed.received d).ingress j byte)
    let b := node model0 p x (.fill f)
    X.cause a b ∧
      (∀ k, (_root_.W2.Mask.execution X (Live model0 p k)).cause a b ↔ x.clock.copy < k) ∧
      ¬ ((added model0 p (Join.guarded u h.cold p n) F0)).programOrder a b ∧
      ¬ Sync (added model0 p (Join.guarded u h.cold p n) F0) X a b ∧
      ¬ Prune.Path (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom a b ∧
      ¬ (leanest model0 p F0 X).cause a b := by
  intro a b
  have rails := (W2.Full.exactEdges fit h done cells0 (model0).source.g.x.cause).mp
    (fun _ _ edge => W2PO.Hull.add edge)
  have ca : X.cause a b := (g.actual.physical _ _).mpr
    (rails d x.row j linked byte f f).1
  have gone : ¬ Prune.Path (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom a b :=
    noEntry u fit h done g ((cells0).write d x.row f) (l := a) rfl
  refine ⟨ca,fun k => ?_,fun edge => gone (.po edge),fun edge => gone (.sync edge),gone,gone⟩
  have time : Live model0 p k b ↔ x.clock.copy < k := (g.visits d x).dates (.fill f) k
  exact ⟨fun edge => time.mp edge.2.1,
    fun t => ⟨g.past k a b ca (time.mpr t),time.mpr t,ca⟩⟩

/-- A real Visit supplies both the ticket and a RowLink. No free choice
    of a different input, posting, checkpoint, or run is involved. -/
theorem gap
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) {d : D} (x : Visit v d n) :
    let Z := leanest model0 p F0 X
    Eligible model0 p F0 X Z ∧
      ∃ j : (Consumer.plan b0 d).Event x.row.r,
        DLayout.RowLink v n d x.row.r (Consumer.plan b0 d) x.row.item j ∧
        ∀ (byte : Fin 1584) (f : F),
          let a : Carrier model0 p := .inl (((model0).placed.received d).ingress j byte)
          let b := node model0 p x (.fill f)
          X.cause a b ∧ ¬ Z.cause a b := by
  intro Z
  let view := (model0).placed.view (rings u h done fit)
  have walk := DLayout.aligned (u.bytes d) (view.controls d).layout h.cold
    done.complete (view.controls d).votes
  obtain ⟨j,link,_⟩ := Capture.locate walk x.row
  refine ⟨eligible g,j,link,fun byte f => ?_⟩
  have lost := ingress u fit h done g x j link byte f
  exact ⟨lost.1,lost.2.2.2.2.2⟩

theorem gapAt
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) {d : D} (x : Visit v d n)
    (k : Nat) (live : x.clock.copy < k) :
    ¬ NativeAt model0 p F0 k := by
  obtain ⟨ok,j,_,lost⟩ := gap u fit h done g x
  intro cover
  have pair := lost 0 .mask
  exact pair.2 ((necessaryAt g (((g.visits d x).dates (.fill .mask) k).mpr live)).mpr
    (cover _ _ (((g.visits d x).dates (.fill .mask) k).mpr live)
      ((g.actual.physical _ _).mp pair.1)) _ ok)

#assert_proof_axioms ingress
#assert_proof_axioms gap
#assert_proof_axioms gapAt
#print axioms gapAt
end SourceCells
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
