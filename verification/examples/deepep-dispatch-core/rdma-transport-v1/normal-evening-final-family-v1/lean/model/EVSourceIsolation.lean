import EVSourceQueueOnly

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

open SourceNative SourceCells SourceVisit

/-- For every real linked row, lose every entry pair and keep every
    exit pair. Full queue clocks and even other causes outside the
    crossing are retained in one alternative execution. -/
theorem splitRails (fixed0 : OnGraph model0)
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) :
    let Z := kept u fit h done p X
    Eligible model0 p F0 X Z ∧
    (∀ a b, X.cause a b → (¬ Outer u fit h done p a ∨ Outer u fit h done p b) → Z.cause a b) ∧
    (∀ i j, Queue u fit h done i j → Z.cause (.inl i) (.inl j)) ∧
    (∀ d, ∀ x : Visit v d n, Actions model0 p F0 Z x ∧ Packet model0 p F0 Z x ∧
      ¬ Join.Recorded model0 p F0 Z) ∧
    ∀ d, ∀ x : Direct.Row v d n, ∀ j : (Consumer.plan b0 d).Event x.r,
      DLayout.RowLink v n d x.r (Consumer.plan b0 d) x.item j →
      ∀ (byte : Fin 1584) (f k : F),
        let enter : Carrier model0 p := .inl (((model0).placed.received d).ingress j byte)
        let write : Carrier model0 p := .inl ((model0).source.write d x f)
        let read : Carrier model0 p := .inl ((model0).source.read d x f)
        let leave : Carrier model0 p := .inl (((model0).placed.received d).ev j.1 x.r (.put j.2 k))
        X.cause enter write ∧ ¬ Z.cause enter write ∧ Z.cause read leave := by
  intro Z
  have ok := eligibleQueue u fit h done g
  refine ⟨ok,?_,fun _ _ => clocks u fit h done g,?_,?_⟩
  · intro a b edge tags
    exact ⟨edge,fun outer _ _ => tags.elim (fun e => False.elim (e outer)) id⟩
  · intro d x
    refine ⟨SourceReads.alsoActions ok.1 (actions fixed0 g x),
      SourceReads.alsoPacket g ok.1 ok.2.1 x,?_⟩
    obtain ⟨_,j,_,lost⟩ := SourceCells.gap u fit h done g x
    intro other
    have ca := (lost 0 .mask).1
    exact noEntryWithClocks u fit h done p X ((cells0).write d x.row .mask)
      (l := .inl (((model0).placed.received d).ingress j 0)) rfl
      ((other.actual.physical _ _).mpr ((g.actual.physical _ _).mp ca))
  intro d x j linked byte f k enter write read leave
  have rails := (W2.Full.exactEdges fit h done cells0 (model0).source.g.x.cause).mp
    (fun _ _ e => W2PO.Hull.add e) d x j linked byte f k
  exact ⟨(g.actual.physical _ _).mpr rails.1,
    noEntryWithClocks u fit h done p X ((cells0).write d x f) (l := enter) rfl,
    (g.actual.physical _ _).mpr rails.2,fun _ _ _ => rfl⟩

#assert_proof_axioms splitRails
#assert_proof_axioms SourceNative.allAt
#assert_proof_axioms SourceReads.separation
#print axioms splitRails
end SourceQueue
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
