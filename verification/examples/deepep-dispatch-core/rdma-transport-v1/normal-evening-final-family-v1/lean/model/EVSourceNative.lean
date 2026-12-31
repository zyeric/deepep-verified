import EVSourceSemantics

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


/- The only old causes that need to be imported are the device/host
    component and the two explicit boundary families. All true-tag cells
    get their entire prescribed order from the serial program itself. -/
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "base0" => W2PO.Sparse.front b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "br0" => W2PO.Sparse.bridge (InPlace.view base0 size0) cells0
local notation "frame0" => W2.Full.framed fit h done cells0

def DevicePart (R : (model0).source.g.E → (model0).source.g.E → Prop) :=
  ∀ e f : (shell0).E, (shell0).x.cause e f → R ⟨false,e⟩ ⟨false,f⟩

theorem originIff (R : (model0).source.g.E → (model0).source.g.E → Prop)
    (po : ∀ e f, (model0).source.g.p.programOrder e f → R e f)
    (tr : ∀ e f i, R e f → R f i → R e i) :
    (∀ e f, (model0).source.g.x.cause e f → R e f) ↔
      DevicePart u fit h done R ∧ W2.Full.Rails product0 R := by
  constructor
  · intro keep
    exact ⟨fun i j edge => keep _ _ (.keep (.keep (.inr (.both edge)))),
      (W2.Full.exactEdges fit h done cells0 R).mp (fun _ _ edge => keep _ _ (.add edge))⟩
  rintro ⟨device,rails⟩
  have raw : ∀ e f, (Collate.graph shell0 (cells0).g).x.cause e f → R e f := by
    rintro e f (lt|same)
    · exact False.elim (Nat.lt_irrefl 0 lt)
    cases same with
    | @both k a b edge =>
      cases k with
      | false => exact device _ _ edge
      | true => exact po _ _ (.inl (.both edge))
  have old : ∀ e f, (br0).x.cause e f → R e f :=
    fun _ _ => W2PO.Hull.least R raw (fun _ _ edge => po _ _ (.inr edge)) tr
  exact fun _ _ => W2PO.Hull.least R old ((W2.Full.exactEdges fit h done cells0 R).mpr rails) tr

/-- Precisely localize which of the already supplied families must
    still be explained if no input cause is to be taken on trust. -/
theorem residual (fixed0 : OnGraph model0)
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) :
    let req := fun e f => Prune.Path (added model0 p (Join.guarded u h.cold p n) F0) X.readsFrom (.inl e) (.inl f)
    (∀ Z, Consistent (added model0 p (Join.guarded u h.cold p n) F0) Z → Z.readsFrom = X.readsFrom →
      ∀ a b, X.cause a b → Z.cause a b) ↔
        DevicePart u fit h done req ∧ W2.Full.Rails product0 req := by
  intro req
  rw [complete fixed0 g, ← originIff u fit h done req
    (fun _ _ po => .po (.inl po)) (fun _ _ _ => Prune.Path.step)]
  constructor
  · exact fun need e f c => (SourceOrder.cutPath g ((g.full n).mpr (Nat.le_refl _) (.inl f))).mpr
      (need e f ((g.full n).mpr (Nat.le_refl _) (.inl f)) c)
  exact fun reach e f live c => (SourceOrder.cutPath g live).mp (reach e f c)

#assert_proof_axioms originIff
#assert_proof_axioms residual
#print axioms residual
end SourceNative
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
