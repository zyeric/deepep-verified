import EVFetchRF

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open EveningC (readOf Read)
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

variable {E A : Type} {P : Program E A Nat} {X T : Execution E Nat} {S : E → Prop}


/-- A set of plain terminal reads may select the initial store. Suppress
only the part of each incoming cone at or above its original writer. -/
def Retain (X : Execution E Nat) (S : E → Prop) (a b : E) :=
  X.cause a b ∧ (S b → a ≠ X.readsFrom b ∧ ¬ X.cause (X.readsFrom b) a)

structure Switched (P : Program E A Nat) (X T : Execution E Nat) (S : E → Prop) : Prop where
  ok : Consistent P T
  order : T.cause = Retain X S
  coherence : T.coherence = X.coherence
  before : ∀ r, S r → FetchPair P r (X.readsFrom r) (T.readsFrom r) ∧
    X.cause (T.readsFrom r) (X.readsFrom r) ∧ Read P T r (T.readsFrom r) 0
  other : ∀ r, ¬ S r → T.readsFrom r = X.readsFrom r ∧ T.readValue r = X.readValue r

def CanSwitch (P : Program E A Nat) (X : Execution E Nat) (S : E → Prop) :=
  ∀ r, S r → ∃ w, FetchPair P r (X.readsFrom r) w ∧
    X.cause w (X.readsFrom r) ∧ X.cause (X.readsFrom r) r

theorem acrossSwitches (ok : Consistent P X) (ready : CanSwitch P X S) :
    ∃ T, Switched P X T S := by
  classical
  let rf := fun r => if e : S r then (ready r e).choose else X.readsFrom r
  let T : Execution E Nat :=
    { X with
      readsFrom := rf
      readValue := fun r => if S r then 0 else X.readValue r
      cause := Retain X S }
  have picked (r : E) (e : S r) :
      FetchPair P r (X.readsFrom r) (T.readsFrom r) ∧
      X.cause (T.readsFrom r) (X.readsFrom r) ∧ X.cause (X.readsFrom r) r := by
    change FetchPair P r _ (rf r) ∧ X.cause (rf r) _ ∧ _
    simp only [rf,dite_eq_left e]
    exact (ready r e).choose_spec
  have changed (r : E) (e : S r) : T.readValue r = 0 := by simp [T,e]
  have other (r : E) (e : ¬ S r) :
      T.readsFrom r = X.readsFrom r ∧ T.readValue r = X.readValue r := by simp [T,rf,e]
  have fact (r : E) (rd : P.access r = .read) :
      P.access (T.readsFrom r) = .write ∧ P.address (T.readsFrom r) = P.address r ∧
      T.readValue r = P.writeValue (T.readsFrom r) := by
    by_cases e : S r
    · have got := (picked r e).1
      exact ⟨got.zero,got.old,(changed r e).trans got.value.symm⟩
    rw [(other r e).1,(other r e).2]
    exact ⟨ok.rfIsWrite rd,ok.rfSameAddress rd,ok.valueAgreement rd⟩
  have valid : Consistent P T := by
    refine ⟨fun {_} a => (fact _ a).1,fun {_} a => (fact _ a).2.1,
      fun {_} a => (fact _ a).2.2,?_,?_,?_,fun i e => ok.causeIrrefl i e.1,
      ok.coherenceTyped,ok.coherenceTrans,ok.coherenceIrrefl,ok.coherenceTotal,
      fun {_ _} a b c e => ok.causalWritesCoherent a b c e.1,ok.initializationCoherent,?_⟩
    · intro a b po
      exact ⟨ok.programOrderCausal po,fun s => ((picked b s).1.site.first a po).elim⟩
    · intro r rd rel acq sc
      have off : ¬ S r := fun e => (picked r e).1.site.plain acq
      rw [(other r off).1] at rel sc ⊢
      exact ⟨ok.directSyncCausal rd rel acq sc,fun s => (off s).elim⟩
    · intro a b c l r
      refine ⟨ok.causeTrans l.1 r.1,fun e => ⟨?_,?_⟩⟩
      · intro eq
        subst a
        exact (r.2 e).2 l.1
      exact fun edge => (r.2 e).2 (ok.causeTrans edge l.1)
    intro a b ca back
    cases back with
    | readsFrom rd =>
      have e := ca.1
      by_cases yes : S a
      · have order := (picked a yes).2
        exact ok.causeIrrefl _ (ok.causeTrans e (ok.causeTrans order.1 order.2))
      rw [(other a yes).1] at e
      exact ok.noCommunicationCycle e (.readsFrom rd)
    | fromRead rd co =>
      change X.coherence (T.readsFrom b) a at co
      by_cases yes : S b
      · obtain ⟨_,wr,loc⟩ := ok.coherenceTyped co
        have pair := (picked b yes).1
        rcases pair.allWrites a wr (loc.symm.trans pair.old) with same|same
        · subst a
          exact ok.coherenceIrrefl _ co
        exact (ca.2 yes).1 same
      rw [(other b yes).1] at co
      exact ok.noCommunicationCycle ca.1 (.fromRead rd co)
  refine ⟨T,valid,rfl,rfl,?_,other⟩
  intro r e
  obtain ⟨pair,lt,edge⟩ := picked r e
  exact ⟨pair,lt,readOf valid pair.site.rd
    ⟨ok.causeTrans lt edge,fun _ => ⟨pair.diff,fun rev => ok.causeIrrefl _ (ok.causeTrans rev lt)⟩⟩
    rfl (changed r e)⟩

#assert_proof_axioms acrossSwitches
#print axioms acrossSwitches
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
