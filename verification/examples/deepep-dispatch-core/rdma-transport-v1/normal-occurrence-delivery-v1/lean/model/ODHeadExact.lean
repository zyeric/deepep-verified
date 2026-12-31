import ODHeadGrant

/-! Forward adequacy audits the selected request on a matching turn.
Necessity only charges an actual hit on that request. No completion
assumption or inference about a different run occurs in either proof. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Head
open Q1.Progress Persistent
set_option maxRecDepth 65536
set_option maxHeartbeats 8500000
variable {B : Launch} {v : Pair.Trace B} {g : Dispatch}
    {i n j : Nat} {c : D} {k : Site}

/-- The underlying quantifiers of Late.RetryService, without its large
output module. -/
def Service (v : Pair.Trace B) :=
  ∀ c k n, (∀ i, n ≤ i → (v.state i c).waiting (B.slice c) k) →
    ∃ i, n ≤ i ∧ (v.offer i).channel = c ∧ (v.offer i).offer.site = k

theorem ticks (action : Issue v g) (due : PersistentAsk v g) : Watch.Ticks v := by
  intro n
  apply Classical.byContradiction
  intro stop
  have fixed : ∀ i, n ≤ i → Watch.counter v i = Watch.counter v n := by
    intro i le
    induction le with
    | refl => rfl
    | @step m hm ih =>
      rcases Watch.step v m with stay | move
      · exact stay.trans ih
      exact False.elim (stop ⟨m,hm,move⟩)
  let ck := Watch.target B (Watch.counter v n)
  have no := Watch.stays v fixed
  have on (i) (ge : n ≤ i) : Request v i ck.1 ck.2 :=
    ⟨by rw [fixed i ge],(no i ge).1⟩
  obtain ⟨i,ge,ticket,cell,_⟩ := visit due on
  have hit := action i _ _ (on i ge) ticket cell
  exact (no i ge).2 (Prod.ext hit.1 hit.2)

theorem turns (action : Issue v g) (due : PersistentAsk v g) :
    Turns v (Watch.counter v) := Watch.ofTicks (ticks action due)

theorem service (action : Issue v g) (due : Asks v g) : Service v :=
  (turns action (persistent due)).hit

theorem retained (on : Request v n c k) (first : First v c k n j) :
    Request v j c k := by
  have fixed (i : Nat) (lo : n ≤ i) (hi : i ≤ j) : Watch.counter v i = Watch.counter v n := by
    induction lo with
    | refl => rfl
    | @step t ge ih =>
      have equal := ih (Nat.le_of_succ_le hi)
      have unchanged : Watch.counter v (t+1) = Watch.counter v t := by
        apply (Watch.rejected v t).mpr
        rw [equal,on.1]
        exact ⟨first.2.2.2.1 t ge (Nat.le_of_succ_le hi),
          fun hit => (first.2.2.2.2 t ge hi).1 (Prod.mk.inj hit)⟩
      exact unchanged.trans equal
  refine ⟨?_,first.2.2.2.1 j first.1 (Nat.le_refl _)⟩
  rw [fixed j first.1 (Nat.le_refl _),on.1]

theorem necessary (cost : Charge v g) (served : Service v) : Asks v g := by
  intro n c k on
  obtain ⟨j,first,_⟩ := (Persistent.exactFirst v).mp served c k n on.2
  exact ⟨j,first.1,cost j c k (retained on first) first.2.1⟩

theorem serviceIff (action : Issue v g) (cost : Charge v g) :
    Asks v g ↔ Service v := ⟨service action,necessary cost⟩

theorem stableIff (action : Issue v g) (cost : Charge v g) :
    PersistentAsk v g ↔ Asks v g :=
  ⟨fun due => necessary cost (turns action due).hit,persistent⟩

theorem turnsIff (action : Issue v g) (cost : Charge v g) :
    Asks v g ↔ Turns v (Watch.counter v) :=
  ⟨fun due => turns action (persistent due),fun pay => necessary cost pay.hit⟩

theorem anyCounter (action : Issue v g) (cost : Charge v g) :
    Asks v g ↔ ∃ p, Turns v p :=
  (turnsIff action cost).trans Watch.fixedObserver.symm

theorem regrantIff (steps : Follows v g) :
    Asks v g ↔ Demand.Regrant v g :=
  (turnsIff (issued (Demand.issues steps)) (charged steps)).trans
    (Demand.iffTurns steps).symm

theorem onceIff (steps : Follows v g) :
    Asks v g ↔ Demand.Once v g := (regrantIff steps).trans (Demand.iffOnce steps)

theorem transfer {h : Dispatch} (left : Issue v g) (right : Charge v h) :
    Asks v g → Asks v h := fun due => necessary right (service left due)

#assert_proof_axioms ticks
#assert_proof_axioms turns
#assert_proof_axioms service
#assert_proof_axioms retained
#assert_proof_axioms necessary
#assert_proof_axioms serviceIff
#assert_proof_axioms stableIff
#assert_proof_axioms turnsIff
#assert_proof_axioms anyCounter
#assert_proof_axioms regrantIff
#assert_proof_axioms onceIff
#assert_proof_axioms transfer
end Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Head
