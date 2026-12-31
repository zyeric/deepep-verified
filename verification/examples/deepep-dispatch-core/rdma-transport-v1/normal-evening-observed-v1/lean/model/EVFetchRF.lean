import EVFetchSite

/-! Exact choices at fixed cause and coherence, with all other observations preserved. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite

open CommVerify.EventGraph

section General
variable {E A V : Type} {P : Program E A V} {Y : Execution E V} {w r : E}

private theorem repoint (ok : Consistent P Y)
    (_rd : P.access r = .read) (wr : P.access w = .write)
    (same : P.address w = P.address r) (plain : ¬ P.acquire r)
    (reverse : ¬ Y.cause r w)
    (laterOff : ∀ i, Y.coherence w i → ¬ Y.cause i r) :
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
      exact reverse causal
    · rw [(retained i eq).1] at causal
      exact ok.noCommunicationCycle causal (.readsFrom read)
  | fromRead read later =>
    change Y.coherence (Z.readsFrom j) i at later
    by_cases eq : j = r
    · subst j
      rw [replaced.1] at later
      exact laterOff i later causal
    · rw [(retained j eq).1] at later
      exact ok.noCommunicationCycle causal (.fromRead read later)

end General

section Pair
variable {E A : Type} {P : Program E A Nat} {Z : Execution E Nat} {r out prior : E}

/-- Fix both orders and every observation outside the selected read. -/
def Selectable (P : Program E A Nat) (Z : Execution E Nat) (r w : E) : Prop :=
  ∃ W, Consistent P W ∧ W.cause = Z.cause ∧ W.coherence = Z.coherence ∧
    W.readsFrom r = w ∧ W.readValue r = P.writeValue w ∧
    ∀ i, i ≠ r → W.readsFrom i = Z.readsFrom i ∧ W.readValue i = Z.readValue i

structure FetchPair (P : Program E A Nat) (r out prior : E) : Prop where
  site : FetchSite P r
  stored : P.access out = .write
  regular : ¬ P.initializes out
  output : P.address out = P.address r
  zero : P.access prior = .write
  initial : P.initializes prior
  old : P.address prior = P.address r
  value : P.writeValue prior = 0
  allWrites : ∀ w, P.access w = .write → P.address w = P.address r → w = prior ∨ w = out

namespace FetchPair
variable (pair : FetchPair P r out prior)
include pair

theorem diff : prior ≠ out := fun eq => pair.regular (eq ▸ pair.initial)

theorem earlier (ok : Consistent P Z) : Z.coherence prior out :=
  ok.initializationCoherent pair.zero pair.stored (pair.old.trans pair.output.symm)
    pair.initial pair.regular

theorem sources (ok : Consistent P Z) :
    Z.readsFrom r = prior ∨ Z.readsFrom r = out :=
  pair.allWrites _ (ok.rfIsWrite pair.site.rd) (ok.rfSameAddress pair.site.rd)

theorem notBack (ok : Consistent P Z) {w : E} (rf : Z.readsFrom r = w) :
    ¬ Z.cause r w := by
  subst w
  exact fun edge => ok.noCommunicationCycle edge (.readsFrom pair.site.rd)

theorem notAfter (ok : Consistent P Z) (rf : Z.readsFrom r = prior) :
    ¬ Z.cause out r := by
  have later : Z.coherence (Z.readsFrom r) out := by
    rw [rf]
    exact pair.earlier ok
  exact fun edge => ok.noCommunicationCycle edge (.fromRead pair.site.rd later)

theorem priorIff (ok : Consistent P Z) :
    Selectable P Z r prior ↔ ¬ Z.cause out r ∧ ¬ Z.cause r prior := by
  constructor
  · rintro ⟨W,valid,same,_,rf,_⟩
    rw [← same]
    exact ⟨pair.notAfter valid rf,pair.notBack valid rf⟩
  rintro ⟨missing,reverse⟩
  apply repoint ok pair.site.rd pair.zero pair.old pair.site.plain reverse
  intro i later
  obtain ⟨_,wr,loc⟩ := ok.coherenceTyped later
  rcases pair.allWrites i wr (loc.symm.trans pair.old) with eq|eq
  · subst i
    exact False.elim (ok.coherenceIrrefl prior later)
  subst i
  exact missing

theorem outputIff (ok : Consistent P Z) :
    Selectable P Z r out ↔ ¬ Z.cause r out := by
  constructor
  · rintro ⟨W,valid,same,_,rf,_⟩
    rw [← same]
    exact pair.notBack valid rf
  intro reverse
  apply repoint ok pair.site.rd pair.stored pair.output pair.site.plain reverse
  intro i later
  obtain ⟨_,wr,loc⟩ := ok.coherenceTyped later
  rcases pair.allWrites i wr (loc.symm.trans pair.output) with eq|eq
  · subst i
    exact False.elim (ok.coherenceIrrefl out (ok.coherenceTrans later (pair.earlier ok)))
  subst i
  exact False.elim (ok.coherenceIrrefl out later)

/-- The converse even ranges over candidates that change coherence,
the values and RF at all other events. -/
theorem forcedOutput (ok : Consistent P Z) :
    (∀ W : Execution E Nat, Consistent P W → W.cause = Z.cause → W.readsFrom r = out) ↔
      Z.cause out r ∨ Z.cause r prior := by
  constructor
  · intro every
    by_cases edge : Z.cause out r
    · exact .inl edge
    right
    apply Classical.byContradiction
    intro rev
    obtain ⟨W,valid,same,_,rf,_⟩ := (pair.priorIff ok).mpr ⟨edge,rev⟩
    exact pair.diff (rf.symm.trans (every W valid same))
  intro test W valid same
  rw [← same] at test
  exact (pair.sources valid).resolve_left fun rf =>
    test.elim (pair.notAfter valid rf) (pair.notBack valid rf)

theorem exactRF (ok : Consistent P Z) :
    (∀ W : Execution E Nat, Consistent P W → W.cause = Z.cause →
      W.readsFrom r = Z.readsFrom r) ↔
      Z.cause out r ∨ Z.cause r prior ∨ Z.cause r out := by
  constructor
  · intro same
    by_cases rev : Z.cause r out
    · exact .inr (.inr rev)
    obtain ⟨W,valid,causal,_,rf,_⟩ := (pair.outputIff ok).mpr rev
    have eq := (same W valid causal).symm.trans rf
    exact ((pair.forcedOutput ok).mp (fun X okX c => (same X okX c).trans eq)).imp_right Or.inl
  intro test W valid causal
  by_cases rev : Z.cause r out
  · have r0 : W.cause r out := by rw [causal]; exact rev
    exact ((pair.sources valid).resolve_right fun rf => pair.notBack valid rf r0).trans
      ((pair.sources ok).resolve_right fun rf => pair.notBack ok rf rev).symm
  have force := (pair.forcedOutput ok).mpr (test.imp_right fun alt => alt.resolve_right rev)
  exact (force W valid causal).trans (force Z ok rfl).symm

end FetchPair
end Pair
#assert_proof_axioms FetchPair.earlier
#assert_proof_axioms FetchPair.sources
#assert_proof_axioms FetchPair.priorIff
#assert_proof_axioms FetchPair.outputIff
#assert_proof_axioms FetchPair.forcedOutput
#assert_proof_axioms FetchPair.exactRF
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
