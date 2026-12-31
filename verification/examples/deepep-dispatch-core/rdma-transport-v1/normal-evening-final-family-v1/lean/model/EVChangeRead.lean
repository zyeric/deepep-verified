import W2Mask

/-! A plain read unordered with the writes at its address may change its
    observations without changing the execution's two order relations. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite

open CommVerify.EventGraph

variable {E A V : Type} {P : Program E A V} {Y : Execution E V} {w r : E}

theorem changeRead (ok : Consistent P Y)
    (_rd : P.access r = .read) (wr : P.access w = .write)
    (same : P.address w = P.address r) (plain : ¬ P.acquire r)
    (quiet : ∀ i, P.access i = .write → P.address i = P.address r →
      ¬ Y.cause i r ∧ ¬ Y.cause r i) :
    ∃ Z, Consistent P Z ∧ Z.cause = Y.cause ∧ Z.coherence = Y.coherence ∧
      Z.readsFrom r = w ∧ Z.readValue r = P.writeValue w ∧
        ∀ i, i ≠ r → Z.readsFrom i = Y.readsFrom i ∧ Z.readValue i = Y.readValue i := by
  classical
  let Z : Execution E V :=
    { Y with
      readsFrom := fun i => if i = r then w else Y.readsFrom i
      readValue := fun i => if i = r then P.writeValue w else Y.readValue i }
  have replaced : Z.readsFrom r = w ∧ Z.readValue r = P.writeValue w := by
    simp [Z]
  have retained (i : E) (diff : i ≠ r) :
      Z.readsFrom i = Y.readsFrom i ∧ Z.readValue i = Y.readValue i := by
    simp [Z, diff]
  have observed (i : E) (typed : P.access i = .read) :
      P.access (Z.readsFrom i) = .write ∧
        P.address (Z.readsFrom i) = P.address i ∧
          Z.readValue i = P.writeValue (Z.readsFrom i) := by
    by_cases eq : i = r
    · subst i
      rw [replaced.1, replaced.2]
      exact ⟨wr, same, rfl⟩
    · obtain ⟨source, value⟩ := retained i eq
      rw [source, value]
      exact ⟨ok.rfIsWrite typed, ok.rfSameAddress typed, ok.valueAgreement typed⟩
  refine ⟨Z, ?_, rfl, rfl, replaced.1, replaced.2, retained⟩
  refine ⟨fun {_} read => (observed _ read).1,
    fun {_} read => (observed _ read).2.1, fun {_} read => (observed _ read).2.2,
    ok.programOrderCausal, ?_, ok.causeTrans, ok.causeIrrefl, ok.coherenceTyped,
    ok.coherenceTrans, ok.coherenceIrrefl, ok.coherenceTotal, ok.causalWritesCoherent,
    ok.initializationCoherent, ?_⟩
  · intro i read rel acq scope
    by_cases eq : i = r
    · subst i
      exact (plain acq).elim
    · rw [(retained i eq).1] at rel scope ⊢
      exact ok.directSyncCausal read rel acq scope
  intro i j causal back
  cases back with
  | readsFrom read =>
    change Y.cause i (Z.readsFrom i) at causal
    by_cases eq : i = r
    · subst i
      rw [replaced.1] at causal
      exact (quiet w wr same).2 causal
    · rw [(retained i eq).1] at causal
      exact ok.noCommunicationCycle causal (.readsFrom read)
  | fromRead read later =>
    change Y.coherence (Z.readsFrom j) i at later
    by_cases eq : j = r
    · subst j
      rw [replaced.1] at later
      obtain ⟨_, typed, addr⟩ := ok.coherenceTyped later
      exact (quiet i typed (addr.symm.trans same)).1 causal
    · rw [(retained j eq).1] at later
      exact ok.noCommunicationCycle causal (.fromRead read later)

#assert_proof_axioms changeRead
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
