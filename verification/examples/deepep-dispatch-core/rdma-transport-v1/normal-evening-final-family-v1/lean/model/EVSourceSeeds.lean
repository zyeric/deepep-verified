import EVSourceSemantics

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {p : Posting v}

namespace SourceCells

/- Canonical references are really at tag true. The host output sample
    and the emitter were redirected elsewhere by Live.mapping. -/
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "rank0" => W2.Full.rank fit h done cells0
local notation "ce" => EveningC.Reference.Event v n

theorem cellOrder (e f : ce) :
    (model0).source.g.x.cause ⟨true,e⟩ ⟨true,f⟩ ↔
      (model0).source.g.p.programOrder ⟨true,e⟩ ⟨true,f⟩ := by
  refine ⟨fun c => ?_,(model0).source.g.ok.programOrderCausal⟩
  exact .inl (.both ((cellCause_iff u fit h done e f).mp c))

theorem rises {e f : (model0).source.g.E}
    (edge : (model0).source.g.x.cause e f) : (rank0).level e ≤ (rank0).level f := by
  rcases (W2.Full.framed fit h done cells0).upper edge with old|higher
  · exact (rank0).rises old
  exact Nat.le_of_lt higher


theorem exactCell
    {F0 : Checks p → (model0).source.g.E} {X : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p F0 X) (e f : ce) (k : Nat) :
    let P := added model0 p (Join.guarded u h.cold p n) F0
    let left : Carrier model0 p := .inl ⟨true,e⟩
    let right : Carrier model0 p := .inl ⟨true,f⟩
    let ord := EveningC.SerialCut.lt (EveningC.Reference.time h.cold e)
      (EveningC.Reference.time h.cold f)
    (P.programOrder left right ↔ ord) ∧ (X.cause left right ↔ ord) ∧
      ¬ SourceOrder.Sync P X left right ∧
      ((_root_.W2.Mask.program P (Live model0 p k)).programOrder left right ↔
        Live model0 p k right ∧ ord) := by
  intro P left right ord
  have source : X.cause left right ↔ ord := (g.actual.physical _ _).trans
    (cellCause_iff u fit h done e f)
  have direct : P.programOrder left right ↔ ord :=
    ⟨fun h => source.mp (g.actual.valid.programOrderCausal h),fun h => .inl (.inl (.both h))⟩
  refine ⟨direct,source,fun hit => hit.2.2.1,fun h => ⟨h.2.1,direct.mp h.2.2⟩,?_⟩
  exact fun h => ⟨g.past _ _ _ (source.mpr h.2) h.1,h.1,direct.mpr h.2⟩

#assert_proof_axioms cellOrder
#assert_proof_axioms rises
#assert_proof_axioms exactCell
end SourceCells
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
