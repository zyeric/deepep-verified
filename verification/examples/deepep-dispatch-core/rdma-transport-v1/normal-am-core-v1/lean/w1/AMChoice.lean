import AMOrder

/-! A precise read-choice test in EventGraph. Keep the program, cause,
coherence and every other read fixed. A value hit can be less restrictive
than a source hit. This is not a statement about physical executions. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph
open scoped Classical
set_option maxHeartbeats 4000000

variable {E A V : Type} {P : Program E A V} {X Y : Execution E V}
    {r w : E}

def Candidate (P : Program E A V) (X : Execution E V) (r w : E) :=
  P.access w = .write ∧ P.address w = P.address r ∧
  (P.release w → P.acquire r → P.scopeCompatible w r → X.cause w r) ∧
  ¬ X.cause r w ∧ ∀ z, X.coherence w z → ¬ X.cause z r

def FixedOrders (X Y : Execution E V) :=
  Y.cause = X.cause ∧ Y.coherence = X.coherence

def Others (X Y : Execution E V) (r : E) :=
  ∀ i, i ≠ r → Y.readsFrom i = X.readsFrom i ∧ Y.readValue i = X.readValue i

theorem candidate (ok : Consistent P X) (rd : P.access r = .read) :
    Candidate P X r (X.readsFrom r) :=
  ⟨ok.rfIsWrite rd,ok.rfSameAddress rd,ok.directSyncCausal rd,
    fun edge => ok.noFutureSource rd edge rfl,fun _ co edge => ok.noOlderSource rd edge co⟩

theorem Candidate.change (h : Candidate P Y r w) (same : FixedOrders X Y) :
    Candidate P X r w := by
  unfold Candidate at h
  rw [same.1,same.2] at h
  exact h

noncomputable def choose (P : Program E A V) (X : Execution E V) (r w : E) :
    Execution E V :=
  { X with
    readsFrom := fun i => if i = r then w else X.readsFrom i
    readValue := fun i => if i = r then P.writeValue w else X.readValue i }

theorem chosen (P : Program E A V) (X : Execution E V) (r w : E) :
    (choose P X r w).readsFrom r = w ∧
    (choose P X r w).readValue r = P.writeValue w ∧
    FixedOrders X (choose P X r w) ∧ Others X (choose P X r w) r :=
  ⟨ite_eq_left rfl,ite_eq_left rfl,⟨rfl,rfl⟩,fun _ ne => ⟨ite_eq_right ne,ite_eq_right ne⟩⟩

/-- The test is sufficient simultaneously for as many reads as desired. -/
theorem replaceReads (ok : Consistent P X) (same : FixedOrders X Y)
    (all : ∀ i, P.access i = .read → Candidate P X i (Y.readsFrom i) ∧
      Y.readValue i = P.writeValue (Y.readsFrom i)) : Consistent P Y := by
  constructor
  · exact fun h => (all _ h).1.1
  · exact fun h => (all _ h).1.2.1
  · exact fun h => (all _ h).2
  · rw [same.1]; exact ok.programOrderCausal
  · rw [same.1]; exact fun h => (all _ h).1.2.2.1
  · rw [same.1]; exact ok.causeTrans
  · rw [same.1]; exact ok.causeIrrefl
  · rw [same.2]; exact ok.coherenceTyped
  · rw [same.2]; exact ok.coherenceTrans
  · rw [same.2]; exact ok.coherenceIrrefl
  · rw [same.2]; exact ok.coherenceTotal
  · rw [same.1,same.2]; exact ok.causalWritesCoherent
  · rw [same.2]; exact ok.initializationCoherent
  intro i j edge comm
  rw [same.1] at edge
  cases comm with
  | readsFrom rd => exact (all _ rd).1.2.2.2.1 edge
  | fromRead rd co =>
    rw [same.2] at co
    exact (all _ rd).1.2.2.2.2 _ co edge

theorem choose_ok (ok : Consistent P X) (can : Candidate P X r w) :
    Consistent P (choose P X r w) := by
  have facts := chosen P X r w
  apply replaceReads ok facts.2.2.1
  intro i rd
  by_cases eq : i = r
  · subst i
    rw [facts.1,facts.2.1]
    exact ⟨can,rfl⟩
  obtain ⟨a,b⟩ := facts.2.2.2 i eq
  rw [a,b]
  exact ⟨candidate ok rd,ok.valueAgreement rd⟩

theorem choice_iff (ok : Consistent P X) (rd : P.access r = .read) :
    Candidate P X r w ↔
      ∃ Y, FixedOrders X Y ∧ Others X Y r ∧ Consistent P Y ∧
        Y.readsFrom r = w ∧ Y.readValue r = P.writeValue w := by
  constructor
  · intro can
    obtain ⟨src,val,same,rest⟩ := chosen P X r w
    exact ⟨_,same,rest,choose_ok ok can,src,val⟩
  rintro ⟨Y,same,_,good,rfl,_⟩
  exact (candidate good rd).change same

/-- Arbitrary read predicates, including the separate word and RF tests. -/
theorem uniform_iff (ok : Consistent P X) (rd : P.access r = .read)
    (T : E → V → Prop) :
    (∀ Y, FixedOrders X Y → Consistent P Y → T (Y.readsFrom r) (Y.readValue r)) ↔
      ∀ z, Candidate P X r z → T z (P.writeValue z) := by
  constructor
  · intro all z can
    obtain ⟨Y,same,_,good,a,b⟩ := (choice_iff ok rd).mp can
    rw [← b,← a]
    exact all Y same good
  intro all Y same good
  rw [good.valueAgreement rd]
  exact all _ ((candidate good rd).change same)

theorem unique_iff (ok : Consistent P X) (rd : P.access r = .read) (expected : E) :
    (∀ Y, FixedOrders X Y → Consistent P Y → Y.readsFrom r = expected) ↔
      ∀ z, z ≠ expected → ¬ Candidate P X r z := by
  rw [uniform_iff ok rd (fun z _ => z = expected)]
  exact ⟨fun h z ne can => ne (h z can),
         fun h z can => Classical.byContradiction (fun ne => h z ne can)⟩

theorem backed_iff (ok : Consistent P X) (live : E → Prop) :
    (∀ Y, FixedOrders X Y → Consistent P Y →
      Consistent (_root_.W2.Mask.program P live) (_root_.W2.Mask.execution Y live)) ↔
    ∀ i, live i → P.access i = .read → ∀ z, Candidate P X i z → live z := by
  constructor
  · intro all i hit rd
    exact (uniform_iff ok rd (fun z _ => live z)).mp
      (fun Y same good => (_root_.W2.Mask.exactRestriction good).mp
        (all Y same good) i hit rd)
  intro guard Y same good
  apply (_root_.W2.Mask.exactRestriction good).mpr
  exact fun i hit rd => guard i hit rd _ ((candidate good rd).change same)

#assert_proof_axioms candidate
#assert_proof_axioms Candidate.change
#assert_proof_axioms chosen
#assert_proof_axioms replaceReads
#assert_proof_axioms choose_ok
#assert_proof_axioms choice_iff
#assert_proof_axioms uniform_iff
#assert_proof_axioms unique_iff
#assert_proof_axioms backed_iff
#print axioms uniform_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
