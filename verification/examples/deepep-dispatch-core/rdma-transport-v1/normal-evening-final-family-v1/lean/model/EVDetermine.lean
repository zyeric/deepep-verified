import W2Mask

/-! On an exposed set closed under address equality, causal coverage of
    coherence and communication fixes both coherence and read observations. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite

open CommVerify.EventGraph

variable {E A V : Type} {P : Program E A V} {Y Z : Execution E V}
  {expose : E → Prop}

theorem determine (ok : Consistent P Y)
    (co : ∀ i j, expose j → Y.coherence i j → Y.cause i j)
    (comm : ∀ i j, expose i → expose j → Communication P Y i j → Y.cause i j)
    (other : Consistent P Z) (cover : ∀ i j, Y.cause i j → Z.cause i j)
    (addr : ∀ i j, P.address i = P.address j → (expose i ↔ expose j)) :
    (∀ i j, expose j → (Z.coherence i j ↔ Y.coherence i j)) ∧
      ∀ r, expose r → P.access r = .read →
        Z.readsFrom r = Y.readsFrom r ∧ Z.readValue r = Y.readValue r := by
  have included (i j : E) (visible : expose j) (edge : Y.coherence i j) : Z.coherence i j := by
    obtain ⟨wi, wj, same⟩ := ok.coherenceTyped edge
    exact other.causalWritesCoherent wi wj same (cover _ _ (co _ _ visible edge))
  refine ⟨?_, ?_⟩
  · intro i j visible
    refine ⟨?_, included i j visible⟩
    intro edge
    obtain ⟨wi, wj, same⟩ := other.coherenceTyped edge
    have ne : i ≠ j := by
      intro eq
      subst j
      exact other.coherenceIrrefl i edge
    rcases ok.coherenceTotal wi wj same ne with fwd | rev
    · exact fwd
    have left : expose i := (addr i j same).mpr visible
    exact False.elim (other.coherenceIrrefl i
      (other.coherenceTrans edge (included j i left rev)))
  intro r visible read
  have sourceVisible : expose (Y.readsFrom r) :=
    (addr _ _ (ok.rfSameAddress read)).mpr visible
  have after : Z.cause (Y.readsFrom r) r :=
    cover _ _ (comm _ _ sourceVisible visible (.readsFrom read))
  have source : Z.readsFrom r = Y.readsFrom r := by
    apply other.readsFromUnique read after
    intro w typed sameAddr
    by_cases same : w = Y.readsFrom r
    · exact .inl same
    rcases ok.coherenceTotal typed (ok.rfIsWrite read)
      (sameAddr.trans (ok.rfSameAddress read).symm) same with older | newer
    · exact .inr (.inl (included _ _ sourceVisible older))
    have writerVisible : expose w := (addr _ _ sameAddr).mpr visible
    exact .inr (.inr (cover _ _ (comm _ _ visible writerVisible (.fromRead read newer))))
  exact ⟨source, (other.valueAgreement read).trans
    ((congrArg P.writeValue source).trans (ok.valueAgreement read).symm)⟩

/-- A backed cut preserves the causal coverage needed by `determine`. -/
theorem restrict (ok : Consistent P Y)
    (co : ∀ i j, expose j → Y.coherence i j → Y.cause i j)
    (comm : ∀ i j, expose i → expose j → Communication P Y i j → Y.cause i j)
    {s : E → Prop} (backs : _root_.W2.Mask.Backed P Y s) :
    let U := _root_.W2.Mask.execution Y s
    (∀ i j, expose j → U.coherence i j → U.cause i j) ∧
      (∀ i j, expose i → expose j →
        Communication (_root_.W2.Mask.program P s) U i j → U.cause i j) := by
  intro U
  have valid : Consistent (_root_.W2.Mask.program P s) U :=
    (_root_.W2.Mask.exactRestriction ok).mpr backs
  constructor
  · intro i j visible edge
    exact ⟨edge.1, edge.2.1, co _ _ visible edge.2.2⟩
  intro i j left right edge
  cases edge with
  | readsFrom read =>
    obtain ⟨live, original⟩ := _root_.W2.Mask.rd.mp read
    have writer := (_root_.W2.Mask.wr.mp (valid.rfIsWrite read)).1
    exact ⟨writer, live, comm _ _ left right (.readsFrom original)⟩
  | fromRead read later =>
    obtain ⟨live, original⟩ := _root_.W2.Mask.rd.mp read
    exact ⟨live, later.2.1, comm _ _ left right (.fromRead original later.2.2)⟩

#assert_proof_axioms determine
#assert_proof_axioms restrict
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
