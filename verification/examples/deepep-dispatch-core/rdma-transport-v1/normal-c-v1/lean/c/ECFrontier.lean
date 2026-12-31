import ECTail

/-! Keep exactly the accesses before a common boundary. Control order
and maps are unchanged, but an inactive event is neither a reader nor
a writer. This applies even when a retained store has no retained reader. -/
namespace EveningC.SerialCut
open CommVerify.EventGraph

variable {E A : Type} {s : Schedule E A} {mode : E → Access}
  {z r i j : E} {limit : Nat}

def window (s : Schedule E A) (limit : Nat) : Schedule E A :=
  replace s fun e => if (s.time e).1 < limit then s.access e else .other

theorem reading :
    (window s limit).access z = .read ↔ s.access z = .read ∧ (s.time z).1 < limit := by
  simp only [window,replace]
  split <;> simp_all

theorem writing :
    (window s limit).access z = .write ↔ s.access z = .write ∧ (s.time z).1 < limit := by
  simp only [window,replace]
  split <;> simp_all

theorem oldCo (co : (execution (window s limit)).coherence i j) :
    (execution s).coherence i j :=
  ⟨(writing.mp co.1).1,(writing.mp co.2.1).1,co.2.2⟩

theorem retain (ok : Consistent (program s) (execution s)) (rd : (window s limit).access r = .read) :
    (window s limit).access (s.fromWrite r) = .write := by
  obtain ⟨read,early⟩ := reading.mp rd
  refine writing.mpr ⟨ok.rfIsWrite read,?_⟩
  apply Nat.lt_of_not_ge
  intro late
  have before : prior s r (s.fromWrite r) := .inl (Nat.lt_of_lt_of_le early late)
  exact ok.noCommunicationCycle before (.readsFrom read)

theorem windowConsistent (ok : Consistent (program s) (execution s)) (t : Nat) :
    Consistent (program (window s t)) (execution (window s t)) where
  rfIsWrite rd := retain ok rd
  rfSameAddress rd := ok.rfSameAddress (reading.mp rd).1
  valueAgreement _ := rfl
  programOrderCausal p := p
  directSyncCausal _ rel := False.elim rel
  causeTrans a b := trans a b
  causeIrrefl i := irrefl (s.time i)
  coherenceTyped co := ⟨co.1,co.2.1,co.2.2.1⟩
  coherenceTrans a b := ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,trans a.2.2.2 b.2.2.2⟩
  coherenceIrrefl i co := irrefl _ co.2.2.2
  coherenceTotal := by
    intro i j wi wj eq ne
    rcases ok.coherenceTotal (writing.mp wi).1 (writing.mp wj).1 eq ne with l|r
    · exact .inl ⟨wi,wj,l.2.2⟩
    · exact .inr ⟨wj,wi,r.2.2⟩
  causalWritesCoherent wi wj eq p := ⟨wi,wj,eq,p⟩
  initializationCoherent _ _ _ h := False.elim h
  noCommunicationCycle := by
    intro i j edge comm
    cases comm with
    | readsFrom rd => exact ok.noCommunicationCycle edge (.readsFrom (reading.mp rd).1)
    | fromRead rd co => exact ok.noCommunicationCycle edge (.fromRead (reading.mp rd).1 (oldCo co))

theorem Tail.fixed (h : Tail s mode)
    {X : Execution E Nat} (ok : Consistent (program (window (replace s mode) limit)) X)
    (rd : (window (replace s mode) limit).access r = .read) :
    X.readsFrom r = s.fromWrite r ∧ X.readValue r = s.value (s.fromWrite r) := by
  have src := retain h.consistentAt rd
  have y := h.span (reading.mp rd).1
  have eq : X.readsFrom r = s.fromWrite r := by
    apply ok.readsFromUnique rd (ok.programOrderCausal y.supply)
    intro z wr addr
    rcases y.separated z (writing.mp wr).1 addr with same | before | after
    · exact .inl same
    · exact .inr (.inl (ok.causalWritesCoherent wr src (Eq.trans addr y.alias.symm)
        (ok.programOrderCausal before)))
    · exact .inr (.inr (ok.programOrderCausal after))
  exact ⟨eq,(ok.valueAgreement rd).trans (congrArg s.value eq)⟩

theorem Tail.stable (h : Tail s mode) {a b : Nat} (le : a ≤ b)
    {X Y : Execution E Nat} (one : Consistent (program (window (replace s mode) a)) X)
    (two : Consistent (program (window (replace s mode) b)) Y)
    (rd : (window (replace s mode) a).access r = .read) :
    (window (replace s mode) b).access r = .read ∧ X.readsFrom r = Y.readsFrom r ∧
    X.readValue r = Y.readValue r := by
  have later : (window (replace s mode) b).access r = .read :=
    reading.mpr ⟨(reading.mp rd).1,Nat.lt_of_lt_of_le (reading.mp rd).2 le⟩
  have l := h.fixed one rd
  have m := h.fixed two later
  exact ⟨later,l.1.trans m.1.symm,l.2.trans m.2.symm⟩

#assert_proof_axioms retain
#assert_proof_axioms windowConsistent
#assert_proof_axioms Tail.fixed
#assert_proof_axioms Tail.stable
#print axioms Tail.stable
end EveningC.SerialCut
