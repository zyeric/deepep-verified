import ODRetryRoster

/-! A deterministic observer of the original choices. It consumes one
roster position iff the current owner is not waiting or really appeared.
Finite prefixes can compute the counter, but no finite test implies its
unboundedness for arbitrary continuations. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Watch
open Q1.Progress
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

variable {B : Launch} {v : Pair.Trace B} {i n : Nat}

def waitingDec (x : World) (a : Input) (k : Site) : Decidable (x.waiting a k) := by
  cases k <;> simp only [World.waiting] <;> infer_instance

def target (B : Launch) (q : Nat) := cycle (Pair.order B) (0,.idle) q

def ready (B : Launch) (x : Pair.State) (z : Choice) (q : Nat) : Bool :=
  let ck := target B q
  !(@decide ((x ck.1).waiting (B.slice ck.1) ck.2) (waitingDec _ _ _)) ||
    decide ((z.channel,z.offer.site) = ck)

def slide (B : Launch) (x : Pair.State) (z : Choice) (q : Nat) :=
  if ready B x z q = true then q+1 else q

def counter (v : Pair.Trace B) : Nat → Nat
  | 0 => 0
  | i+1 => slide B (v.state i) (v.offer i) (counter v i)

def consume (B : Launch) (state : Pair.State × Nat) (z : Choice) : Pair.State × Nat :=
  ((Pair.tick B z state.1).getD state.1,slide B state.1 z state.2)

def observe (B : Launch) (zs : List Choice) :=
  zs.foldl (consume B) (Pair.initial B,0)

theorem fromPrefix (cold : v.state 0 = Pair.initial B) (n : Nat) :
    observe B ((List.range n).map v.offer) = (v.state n,counter v n) := by
  induction n with
  | zero => rw [cold]; rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton]
    unfold observe at ih ⊢
    rw [List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,consume,v.step n]
    rfl

theorem step (v : Pair.Trace B) (i : Nat) :
    counter v (i+1) = counter v i ∨ counter v (i+1) = counter v i + 1 := by
  rw [counter,slide]
  split <;> simp

theorem rejected (v : Pair.Trace B) (i : Nat) :
    counter v (i+1) = counter v i ↔
      let ck := target B (counter v i)
      (v.state i ck.1).waiting (B.slice ck.1) ck.2 ∧
        ((v.offer i).channel,(v.offer i).offer.site) ≠ ck := by
  rw [counter,slide]
  have truth (p q : Prop) [Decidable p] [Decidable q] (n : Nat) :
      (if (!decide p || decide q) = true then n+1 else n) = n ↔ p ∧ ¬q := by
    by_cases h : p <;> by_cases s : q <;> simp [h,s]
  let ck := target B (counter v i)
  exact @truth ((v.state i ck.1).waiting (B.slice ck.1) ck.2)
    (((v.offer i).channel,(v.offer i).offer.site) = ck) (waitingDec _ _ _) inferInstance (counter v i)

theorem stays (v : Pair.Trace B) {n : Nat}
    (still : ∀ i, n ≤ i → counter v i = counter v n) :
    ∀ i, n ≤ i →
      let ck := target B (counter v n)
      (v.state i ck.1).waiting (B.slice ck.1) ck.2 ∧
        ((v.offer i).channel,(v.offer i).offer.site) ≠ ck := by
  intro i hi
  have eq := (still (i+1) (Nat.le_succ_of_le hi)).trans (still i hi).symm
  have stopped := (rejected v i).mp eq
  rw [still i hi] at stopped
  exact stopped

def Ticks (v : Pair.Trace B) :=
  ∀ n, ∃ i, n ≤ i ∧ counter v (i+1) = counter v i + 1

theorem ofTicks (tick : Ticks v) : Turns v (counter v) := by
  refine ⟨step v,fun n _ => tick n,?_⟩
  intro i go c k atSlot wait
  have named : target B (counter v i) = (c,k) := atSlot
  apply Prod.mk.inj
  apply Classical.byContradiction
  intro miss
  have same : counter v (i+1) = counter v i := by
    apply (rejected v i).mpr
    rw [named]
    exact ⟨wait,miss⟩
  omega

theorem exactTicks :
    (∀ c k n, (∀ i, n ≤ i → (v.state i c).waiting (B.slice c) k) →
      ∃ i, n ≤ i ∧ (v.offer i).channel = c ∧ (v.offer i).offer.site = k) ↔ Ticks v := by
  refine ⟨?_,fun tick => (ofTicks tick).hit⟩
  intro paid n
  apply Classical.byContradiction
  intro stop
  have fixed : ∀ i, n ≤ i → counter v i = counter v n := by
    intro i le
    induction le with
    | refl => rfl
    | @step j hj ih =>
      rcases step v j with stay | go
      · exact stay.trans ih
      · exact False.elim (stop ⟨j,hj,go⟩)
  have failed := stays v fixed
  let ck := target B (counter v n)
  obtain ⟨i,hi,c,k⟩ := paid ck.1 ck.2 n (fun j hj => (failed j hj).1)
  exact (failed i hi).2 (Prod.ext c k)

theorem fixedObserver :
    (∃ p, Turns v p) ↔ Turns v (counter v) :=
  ⟨fun ⟨_,h⟩ => ofTicks (exactTicks.mp h.hit),fun h => ⟨_,h⟩⟩

#assert_proof_axioms fromPrefix
#assert_proof_axioms step
#assert_proof_axioms rejected
#assert_proof_axioms stays
#assert_proof_axioms ofTicks
#assert_proof_axioms exactTicks
#assert_proof_axioms fixedObserver
end Q1.OccurrenceDelivery.SourceCall.Retry.Watch
