import EVSourceWhole
import EVSourceRetain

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

namespace SourceReads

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

open SourceVisit

/-- Neither preservation of all observed packets and direct actions, nor
    even the original complete stream of RF, values and coherence implies
    source coverage. The very same Z works for every selected row. -/
theorem separation (fixed0 : OnGraph model0)
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) :
    let Z := leanest model0 p F0 X
    Retains model0 p F0 X Z ∧
    (∀ d, ∀ x : Visit v d n, ¬ Join.Recorded model0 p F0 Z ∧
      ∃ j : (Consumer.plan b0 d).Event x.row.r,
        DLayout.RowLink v n d x.row.r (Consumer.plan b0 d) x.row.item j ∧
        ∀ (byte : Fin 1584) (f : F),
          let a : Carrier model0 p := .inl (((model0).placed.received d).ingress j byte)
          let b := node model0 p x (.fill f)
          X.cause a b ∧ ¬ Z.cause a b) := by
  intro Z
  refine ⟨retains fixed0 g,fun d x => ?_⟩
  obtain ⟨_,j,link,lost⟩ := SourceCells.gap u fit h done g x
  refine ⟨?_,j,link,lost⟩
  have missing := lost 0 .mask
  intro other
  exact missing.2 ((other.actual.physical _ _).mpr ((g.actual.physical _ _).mp missing.1))

#assert_proof_axioms SourcePackage.atSource
#assert_proof_axioms separation
#print axioms separation
end SourceReads
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
