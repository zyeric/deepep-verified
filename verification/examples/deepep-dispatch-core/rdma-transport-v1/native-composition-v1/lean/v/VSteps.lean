import VTest
import BContinue

namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {a : Input} {u v : Run a} {m : Mode} {d c : D} {n i j k : Nat}

/-- Mandatory backwards propagation needs only exact close and, in the
fresh case, the true retirement bits at the steps taken. -/
theorem backward (init : u.state 0 = World.initial a)
    (le : n ≤ j) (policy : m = .fresh → ∀ i, n ≤ i → i < j → Now u i)
    (ok : Viable m u d j) : Viable m u d n := by
  induction le with
  | refl => exact ok
  | @step i hi ih =>
    have step := ok.1 i (Nat.lt_succ_self _)
    exact ih (fun eq l h lt => policy eq l h (by omega))
      ⟨fun l lt => ok.1 l (by omega),
       prior (possible _ _ init _) (fun f => policy f i hi (by omega)) step.exit ok.2⟩

theorem necessary (init : u.state 0 = World.initial a) (same : Same u v n)
    (fresh : m = .fresh → FreshAfter v n) (later : n ≤ j)
    (done : Complete a (v.cut j)) (ok : Reads v d j) : Viable m u d n := by
  have start := same.1.symm.trans init
  apply (sameTest init same m d).mpr
  exact backward start later (fun f l hl _ => fresh f l hl)
    ⟨ok,.inl (stopped start d j (done.exited d))⟩

theorem simpleRead (inside : Interior u i) (simple : Simple m u i) (d : D) :
    ReadAt u d i := by
  constructor
  · intro s w req
    refine ⟨i,Nat.le_refl _,?_⟩
    rcases simple with now | ⟨_,old⟩
    · rw [show u.values i = _ from now]; rfl
    obtain ⟨_,_,bad,_⟩ := old _ _ (sampled u d s w req).2.1
    contradiction
  · intro s r ask
    refine ⟨i,Nat.le_refl _,?_⟩
    rcases simple with now | ⟨_,old⟩
    · rw [raw,show u.values i = _ from now]
      exact (Nat.min_self _).symm
    obtain ⟨_,_,bad,_⟩ := old _ _ ask
    contradiction
  · intro site _ full
    exact False.elim (Nat.ne_of_lt (inside d site) full)

theorem splice (init : u.state 0 = World.initial a) (before : Reads u d n)
    (_le : n ≤ j) (middle : ∀ i, n ≤ i → i < j → Interior u i ∧ Simple m u i)
    (ready : Aligned (board u d j)) (latest : FreshAfter u j) : ∀ i, ReadAt u d i := by
  apply resume init _ ((aligned_iff _).mp ready) latest
  intro i lt
  by_cases hi : i < n
  · exact before i hi
  have h := middle i (by omega) lt
  exact simpleRead h.1 h.2 d

theorem policyAfter (init : u.state 0 = World.initial a)
    (middle : ∀ i, n ≤ i → i < j → Simple m u i) (latest : FreshAfter u j) :
    ∀ i, n ≤ i → Policy m u i := by
  intro i lo
  by_cases earlier : i < j
  · exact (middle i lo earlier).policy init
  exact Simple.policy (.inl (latest i (by omega))) init

#assert_proof_axioms backward
#assert_proof_axioms necessary
#assert_proof_axioms splice
end Q1.Progress.Viability
