import AMDataMinimal

/-! Between consecutive writes, time and address tests on a read
are exactly a test of its designated source. The first write needs
a choice only when some read uses it but no selected read does. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
open EveningC.SerialCut (prior)
open _root_.W2.Open (Intervals)
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

variable {E A : Type} {s : EveningC.SerialCut.Schedule E A}
    {U : E → Prop} {i j r : E}

theorem NextWriter.source (h : NextWriter s i j) (span : Intervals s) :
    MidRead s i j r ↔ s.access r = .read ∧ s.fromWrite r = i := by
  constructor
  · exact fun m => ⟨m.read,((basis_source span m.read).mp (h.incoming m)).symm⟩
  rintro ⟨rd,rfl⟩
  have a := span.spans r rd
  refine ⟨rd,a.alias,a.supply,?_⟩
  rcases a.separated j h.last (h.same.symm.trans a.alias) with eq|early|late
  · have bad := h.time
    rw [eq] at bad
    exact (EveningC.SerialCut.irrefl _ bad).elim
  · exact (EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans h.time early)).elim
  exact late

def Supplies (s : EveningC.SerialCut.Schedule E A) (U : E → Prop) (i : E) :=
  ∃ r, U r ∧ s.fromWrite r = i

theorem gapSource_iff (span : Intervals s) (active : ∀ r, U r → s.access r = .read) :
    FirstGap s U i j ↔ NextWriter s i j ∧ ¬ HasEarlier s i ∧
      Supplies s (fun r => s.access r = .read) i ∧ ¬ Supplies s U i := by
  constructor
  · intro g
    obtain ⟨q,m⟩ := g.someRead
    refine ⟨g.pair,g.initial,⟨q,(g.pair.source span).mp m⟩,?_⟩
    rintro ⟨z,hit,src⟩
    exact g.unused z ((g.pair.source span).mpr ⟨active z hit,src⟩) hit
  rintro ⟨pair,init,⟨q,a⟩,miss⟩
  exact ⟨pair,init,⟨q,(pair.source span).mpr a⟩,fun z m hit =>
    miss ⟨z,hit,((pair.source span).mp m).2⟩⟩

#assert_proof_axioms NextWriter.source
#assert_proof_axioms gapSource_iff
#print axioms gapSource_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
