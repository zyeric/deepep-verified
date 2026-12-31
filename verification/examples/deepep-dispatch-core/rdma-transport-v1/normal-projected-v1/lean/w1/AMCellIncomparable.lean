import AMAllDevice

/-! The canonical sparse model preserves the old within-cell order.
The two pulls of any one row have identical microtime regardless of
field. Distinct pulls are therefore incomparable in the final graph. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Issue Event Posting)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}

def IncomparablePulls {u : DLayout.SharedInput B} (s : Source v n u)
    (a : Visit v d n) (f g : F) :=
  let i := s.read d a.row f
  let j := s.read d a.row g
  Marked s i ∧ Marked s j ∧ i ≠ j ∧ ¬ s.g.x.cause i j ∧ ¬ s.g.x.cause j i

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n

section Components
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "g0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "base0" => W2PO.Sparse.front b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "view0" => InPlace.view base0 size0

/-- Both endpoints lie at level one. The added frame cannot change
their order. The internal projection of the old bridge is exact. -/
theorem cellCause_iff (i j : EveningC.Reference.Event v n) :
    (model0).source.g.x.cause ⟨true,i⟩ ⟨true,j⟩ ↔ (cells0).g.x.cause i j := by
  have inner := W2PO.Device.internal (W2PO.Sparse.top g0) (W2PO.Sparse.bridge view0 cells0)
    (i := true) (x := i) (y := j)
  constructor
  · intro edge
    have upper := (W2.Full.framed fit h done cells0).upper
      (i := ⟨true,i⟩) (j := ⟨true,j⟩) edge
    rcases upper with old|lt
    · exact inner.mp old
    exact (Nat.lt_irrefl 1 lt).elim
  intro edge
  exact W2PO.Hull.keep (inner.mpr edge)
end Components

theorem pullNoCause (x : Direct.Row v d n) (f g : F) :
    ¬ (model0).source.g.x.cause ((model0).source.read d x f) ((model0).source.read d x g) := by
  intro edge
  have old := (cellCause_iff u fit h done (.pull d x f) (.pull d x g)).mp edge
  exact EveningC.SerialCut.irrefl (EveningC.Reference.time h.cold (.pull d x f)) old

theorem canonicalPulls (a : Visit v d n) (f g : F) (ne : f ≠ g) :
    IncomparablePulls (model0).source a f g := by
  let left : Port v n := ⟨d,a,.work f⟩
  let right : Port v n := ⟨d,a,.work g⟩
  refine ⟨⟨left,.inl rfl⟩,⟨right,.inl rfl⟩,?_,pullNoCause u fit h done a.row f g,
    pullNoCause u fit h done a.row g f⟩
  intro eq
  have same := (left.read_iff right u fit h done).mp eq
  have layer : Layer.work f = Layer.work g := congrArg Port.layer same
  exact ne (Layer.work.inj layer)

theorem canonicalTotal_iff : MarkedTotal (model0).source ↔ ¬ Nonempty (Issue v) := by
  constructor
  · rintro total ⟨i⟩
    obtain ⟨a,_⟩ := visit h.cold done i
    obtain ⟨left,right,ne,forward,backward⟩ :=
      canonicalPulls u fit h done a (.x 7) (.x 8) (by intro eq; exact (by decide : (7 : CommVerify.DeepEP.Normal.XWord) ≠ 8) (F.x.inj eq))
    exact (total _ _ left right ne).elim forward backward
  rintro none e f ⟨a,_⟩
  exact (none ⟨a.visit.issue⟩).elim

theorem canonicalAll_iff (main : Endpoint model0)
    {p : Posting v} {R : Event p → Event p → Prop}
    (g : FieldOrder.Builds u h.cold p R) (safe : Acyclic R) :
    AllDevice model0 p R ↔ ¬ Nonempty (Issue v) := by
  constructor
  · exact fun all => (canonicalTotal_iff u fit h done).mp (totalNeeded (onGraph main) g safe all)
  intro none X ok i j e f first
  cases first with
  | rd a => exact (none ⟨a.visit.issue⟩).elim
  | wr a => exact (none ⟨a.visit.issue⟩).elim

#assert_proof_axioms cellCause_iff
#assert_proof_axioms pullNoCause
#assert_proof_axioms canonicalPulls
#assert_proof_axioms canonicalTotal_iff
#assert_proof_axioms canonicalAll_iff
#print axioms cellCause_iff
#print axioms canonicalTotal_iff
#print axioms canonicalAll_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
