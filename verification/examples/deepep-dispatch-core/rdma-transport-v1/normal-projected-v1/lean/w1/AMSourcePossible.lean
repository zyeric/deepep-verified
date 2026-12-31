import AMCutOrder

/-! Candidate sources with both orders free. Choose a single pivot
writer, put its upward cone last, and put the pivot before the rest of
that cone. Its only coherence successors are its forced same-cell
successors. The same pair of orders serves every query at the pivot. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program prior)
open _root_.W2.Open (Intervals)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {E A : Type} {s : EveningC.SerialCut.Schedule E A}
    {R : E → E → Prop} {X : Execution E Nat} {r w : E}

def Possible (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop) (r w : E) :=
  s.access w = .write ∧ s.addr w = s.addr r ∧ ¬ Chain R r w ∧
  ∀ z, s.access z = .write → s.addr z = s.addr r → Chain R w z → ¬ Chain R z r

theorem necessary (ok : Consistent (ordered (program s) R) X)
    (can : Candidate (ordered (program s) R) X r w) : Possible s R r w := by
  obtain ⟨wr,same,_,no,after⟩ := can
  refine ⟨wr,same,fun path => no (path.causal ok),?_⟩
  intro z wz loc first last
  exact after z (ok.causalWritesCoherent wr wz (same.trans loc.symm) (first.causal ok))
    (last.causal ok)

theorem pivot (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) (w : E) :
    ∃ X, Consistent (ordered (program s) R) X ∧ X.cause = Chain R ∧
      ∀ z, X.coherence w z → Chain R w z := by
  let L (z : E) := z ≠ w ∧ ¬ Chain R w z
  have lower : ∀ i j, Chain R i j → L j → L i := by
    intro i j path hit
    refine ⟨?_,fun before => hit.2 (.join before path)⟩
    rintro rfl
    exact hit.2 path
  obtain ⟨Y,ok,ca,co,_⟩ := WriterOrder.realize span rank sub L lower
  refine ⟨Y,ok,ca,?_⟩
  intro z edge
  have ne : z ≠ w := by rintro rfl; exact ok.coherenceIrrefl _ edge
  apply Classical.byContradiction
  intro miss
  have inside0 : L z := ⟨ne,miss⟩
  rw [co] at edge
  rcases edge.2.2.2 with ⟨_,out⟩ | ⟨same,_⟩
  · exact out inside0
  exact (same.mpr inside0).1 rfl

theorem pivotChoices (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) (w : E) :
    ∃ X, Consistent (ordered (program s) R) X ∧ X.cause = Chain R ∧
      ∀ r, Candidate (ordered (program s) R) X r w ↔ Possible s R r w := by
  obtain ⟨X,ok,ca,co⟩ := pivot span rank sub w
  refine ⟨X,ok,ca,fun r => ⟨necessary ok,?_⟩⟩
  rintro ⟨wr,eq,avoid,no⟩
  refine ⟨wr,eq,fun rel => False.elim rel,?_,?_⟩
  · rw [ca]
    exact avoid
  intro z after
  obtain ⟨_,wz,loc⟩ := ok.coherenceTyped after
  rw [ca]
  exact no z wz (loc.symm.trans eq) (co z after)

theorem realize_iff (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) (rd : s.access r = .read) :
    Possible s R r w ↔ ∃ Y, Consistent (ordered (program s) R) Y ∧
      Y.cause = Chain R ∧ Y.readsFrom r = w ∧ Y.readValue r = s.value w := by
  constructor
  · intro choice
    obtain ⟨X,ok,ca,choices⟩ := pivotChoices span rank sub w
    obtain ⟨Y,orders,_,good,src,val⟩ :=
      (choice_iff (r := r) (w := w) ok rd).mp ((choices r).mpr choice)
    exact ⟨Y,good,orders.1.trans ca,src,val⟩
  rintro ⟨X,ok,_,rfl,_⟩
  exact necessary ok (candidate ok rd)

theorem sources_iff (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) (rd : s.access r = .read)
    (T : E → Nat → Prop) :
    (∀ X, Consistent (ordered (program s) R) X → T (X.readsFrom r) (X.readValue r)) ↔
    ∀ w, Possible s R r w → T w (s.value w) := by
  constructor
  · intro all w can
    obtain ⟨Y,ok,_,src,val⟩ := (realize_iff span rank sub rd).mp can
    rw [← val,← src]
    exact all Y ok
  intro all X ok
  rw [ok.valueAgreement (r := r) rd]
  exact all _ (necessary ok (candidate ok rd))

theorem valueOnly (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) (rd : s.access r = .read) (n : Nat) :
    (∀ X, Consistent (ordered (program s) R) X → X.readValue r = n) ↔
    ∀ w, Possible s R r w → s.value w = n :=
  sources_iff span rank sub rd (fun _ a => a = n)

theorem sourceOnly (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) (rd : s.access r = .read) (a : E) :
    (∀ X, Consistent (ordered (program s) R) X → X.readsFrom r = a) ↔
    ∀ w, Possible s R r w → w = a :=
  sources_iff span rank sub rd (fun z _ => z = a)

#assert_proof_axioms necessary
#assert_proof_axioms pivot
#assert_proof_axioms pivotChoices
#assert_proof_axioms realize_iff
#assert_proof_axioms sources_iff
#assert_proof_axioms valueOnly
#assert_proof_axioms sourceOnly
#print axioms sources_iff
#print axioms realize_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
