import ODWorkerBacklog
import ODGrantOwner
import ODRetryPersistent

/-! Forward use only needs issue on an enabled slot. The converse
audits ownership of observed attempts and uses persistent waiting. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Demand
open Q1.Progress Persistent
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
variable {B : Launch} {v : Pair.Trace B} {d : Dispatch} {a : Actor}
    {n j t : Nat} {c : D} {k : Site}

def Once (v : Pair.Trace B) (d : Dispatch) : Prop :=
  ∀ a n, Pending B (v.state n) a → ∃ i, n ≤ i ∧ d i = some a

theorem sustaining (all : Once v d) : Regrant v d :=
  fun a n on => all a n (on n (Nat.le_refl _))

theorem initialDemand (steps : Follows v d) (ticks : Watch.Ticks v) : Once v d := by
  intro a n request
  obtain ⟨z,mem,on⟩ := request
  let k := resolve (B.slice a.1) (v.state n a.1) z
  change (v.state n a.1).waiting (B.slice a.1) k at on
  have ne : k ≠ .idle := by intro eq; rw [eq] at on; exact on
  have same : Grant.owner a.1 k = a :=
    Grant.owned (a := a) (A := B.slice a.1) (x := v.state n a.1) (z := z) mem ne rfl
  obtain ⟨j,first,_⟩ :=
    (Persistent.exactFirst v).mp (Watch.exactTicks.mpr ticks) a.1 k n on
  exact ⟨j,first.1,(Grant.granted (c := a.1) (k := k) (i := j) steps ne first.2.1).trans
    (congrArg some same)⟩

theorem iffTicks (steps : Follows v d) : Regrant v d ↔ Watch.Ticks v :=
  ⟨fun live => Watch.exactTicks.mp (service (issues steps) live),
    fun tick => sustaining (initialDemand steps tick)⟩

theorem iffOnce (steps : Follows v d) : Regrant v d ↔ Once v d :=
  ⟨fun live => initialDemand steps ((iffTicks steps).mp live),sustaining⟩

theorem iffTurns (steps : Follows v d) :
    Regrant v d ↔ Turns v (Watch.counter v) :=
  ⟨turns (issues steps),fun pay => (iffTicks steps).mpr (Watch.exactTicks.mp pay.hit)⟩

theorem crossing (d : Dispatch) (a : Actor) (le : n ≤ j) (lo : pc d a n ≤ t)
    (hi : t < pc d a j) :
    ∃ i, n ≤ i ∧ i < j ∧ pc d a i = t ∧ d i = some a := by
  induction le with
  | refl => exact (Nat.not_lt_of_ge lo hi).elim
  | @step m ge ih =>
    by_cases prev : t < pc d a m
    · obtain ⟨i,atN,lt,eq,tag⟩ := ih prev
      exact ⟨i,atN,Nat.lt_succ_of_lt lt,eq,tag⟩
    rw [pc] at hi
    split at hi
    · rename_i tag
      exact ⟨m,ge,Nat.lt_succ_self _,by omega,tag⟩
    · contradiction

theorem within {r : Role} {z : Cell} (step : Issues v d) (first : First v c k n j)
    (mem : z ∈ phases c r)
    (decode : ∀ (A : Input) (x : World), x.Sound A → x.waiting A k → resolve A x z = k) :
    pc d (c,r) j < pc d (c,r) n + (phases c r).length := by
  obtain ⟨t,lo,hi,slotZ⟩ := near mem (pc d (c,r) n)
  apply Classical.byContradiction
  intro over
  obtain ⟨i,ge,lt,eq,tag⟩ := crossing d (c,r) first.1 lo
    (Nat.lt_of_lt_of_le hi (Nat.le_of_not_gt over))
  have on := first.2.2.2.1 i ge (Nat.le_of_lt lt)
  have chosen : resolve (B.slice c) (v.state i c) (slot d (c,r) i) = k := by
    rw [slot,eq,slotZ]
    exact decode (B.slice c) (v.state i c) ((v.channel c).sound i) on
  have ok : Ready B (v.state i) (c,r) (slot d (c,r) i) := by
    change (v.state i c).waiting (B.slice c) (resolve (B.slice c) (v.state i c) (slot d (c,r) i))
    rw [chosen]
    exact on
  have key := step i (c,r) tag ok
  change ((v.offer i).channel,(v.offer i).offer.site) =
    (c,resolve (B.slice c) (v.state i c) (slot d (c,r) i)) at key
  rw [chosen] at key
  exact (first.2.2.2.2 i ge lt).1 (Prod.mk.inj key)

theorem deadline (steps : Follows v d) (live : Regrant v d)
    (on : (v.state n c).waiting (B.slice c) k) :
    let a := Grant.owner c k
    ∃ j, First v c k n j ∧ (∀ l, First v c k n l → j = l) ∧ d j = some a ∧
      pc d a j < pc d a n + (phases a.1 a.2).length ∧ pc d a j < pc d a n + 3 := by
  intro a
  obtain ⟨m,first,one⟩ := (Persistent.exactFirst v).mp
    (service (issues steps) live) c k n on
  have ne : k ≠ .idle := by intro eq; rw [eq] at on; exact on
  obtain ⟨r,z,mem,decode⟩ := assigned c k ne
  have owner : a = (c,r) := Grant.owned (a := (c,r)) (z := z) (A := B.slice c)
    (x := v.state n c) mem ne (decode (B.slice c) (v.state n c) ((v.channel c).sound n) on)
  have lt : pc d a m < pc d a n + (phases a.1 a.2).length := by
    rw [owner]
    exact within (r := r) (z := z) (issues steps) first mem decode
  exact ⟨m,first,one,Grant.granted (c := c) (i := m) steps ne first.2.1,lt,
    Nat.lt_of_lt_of_le lt (Nat.add_le_add_left (bound a) _)⟩

#assert_proof_axioms sustaining
#assert_proof_axioms initialDemand
#assert_proof_axioms iffTicks
#assert_proof_axioms iffOnce
#assert_proof_axioms iffTurns
#assert_proof_axioms crossing
#assert_proof_axioms within
#assert_proof_axioms deadline
end Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Demand
