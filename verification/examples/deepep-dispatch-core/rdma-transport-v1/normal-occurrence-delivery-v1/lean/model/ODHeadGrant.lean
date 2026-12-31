import ODDemandExact

/-! One entry of the actual observer at each cut. The scheduler sees
only a waiting request and its owner. The two one-step implications
are separate obligations on the implementation. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Head
open Q1.Progress Persistent
set_option maxRecDepth 65536
set_option maxHeartbeats 8500000
variable {B : Launch} {v : Pair.Trace B} {g : Dispatch} {a : Actor}
    {i n j : Nat} {c : D} {k : Site}

def Request (v : Pair.Trace B) (i : Nat) (c : D) (k : Site) :=
  Watch.target B (Watch.counter v i) = (c,k) ∧
    (v.state i c).waiting (B.slice c) k

def Asks (v : Pair.Trace B) (g : Dispatch) :=
  ∀ n c k, Request v n c k → ∃ j, n ≤ j ∧ g j = some (Grant.owner c k)

def PersistentAsk (v : Pair.Trace B) (g : Dispatch) :=
  ∀ n c k, (∀ i, n ≤ i → Request v i c k) →
    ∃ j, n ≤ j ∧ g j = some (Grant.owner c k)

def Issue (v : Pair.Trace B) (g : Dispatch) :=
  ∀ i c k, Request v i c k → g i = some (Grant.owner c k) →
    slot g (Grant.owner c k) i = Grant.cellOf k → Hit v c k i

def Charge (v : Pair.Trace B) (g : Dispatch) :=
  ∀ i c k, Request v i c k → Hit v c k i → g i = some (Grant.owner c k)

theorem fromPrefix (cold : v.state 0 = Pair.initial B) :
    Request v n c k ↔
      let x := Watch.observe B ((List.range n).map v.offer)
      Watch.target B x.2 = (c,k) ∧ (x.1 c).waiting (B.slice c) k := by
  rw [Watch.fromPrefix cold]
  rfl

theorem active (on : Request v n c k) : k ≠ .idle := by
  intro eq
  have yes := on.2
  rw [eq] at yes
  exact yes

theorem identify (on : Request v n c k) :
    Grant.cellOf k ∈ phases c (Grant.owner c k).2 ∧
    resolve (B.slice c) (v.state n c) (Grant.cellOf k) = k := by
  obtain ⟨r,z,mem,rule⟩ := assigned c k (active on)
  have eq := rule (B.slice c) (v.state n c) ((v.channel c).sound n) on.2
  have own : Grant.owner c k = (c,r) :=
    Grant.owned (a := (c,r)) (A := B.slice c) (x := v.state n c) (z := z) mem (active on) eq
  have cell : Grant.cellOf k = z := by
    rw [← eq]
    exact Grant.resolved (A := B.slice c) (x := v.state n c) (z := z) (by rw [eq]; exact active on)
  rw [own,cell]
  exact ⟨mem,eq⟩

theorem issued (steps : Demand.Issues v g) : Issue v g := by
  intro i c k on ticket cell
  have key : resolve (B.slice c) (v.state i c) (slot g (Grant.owner c k) i) = k :=
    by rw [cell]; exact (identify on).2
  have ok : Demand.Ready B (v.state i) (Grant.owner c k) (slot g (Grant.owner c k) i) := by
    change (v.state i c).waiting (B.slice c)
      (resolve (B.slice c) (v.state i c) (slot g (Grant.owner c k) i))
    rw [key]
    exact on.2
  have actual := steps i _ ticket ok
  change ((v.offer i).channel,(v.offer i).offer.site) =
    (c,resolve (B.slice c) (v.state i c) (slot g (Grant.owner c k) i)) at actual
  rw [key] at actual
  exact Prod.mk.inj actual

theorem charged (steps : Follows v g) : Charge v g :=
  fun i c k on hit => Grant.granted (i := i) (c := c) (k := k) steps (active on) hit

theorem single (paid : Demand.Once v g) : Asks v g := by
  intro n c k on
  have request : Demand.Pending B (v.state n) (Grant.owner c k) := by
    refine ⟨Grant.cellOf k,(identify on).1,?_⟩
    change (v.state n c).waiting (B.slice c) (resolve (B.slice c) (v.state n c) (Grant.cellOf k))
    rw [(identify on).2]
    exact on.2
  exact paid _ n request

theorem recurring (paid : Recurs g) : Asks v g :=
  fun n c k _ => paid (Grant.owner c k) n

theorem persistent (due : Asks v g) : PersistentAsk v g :=
  fun n c k on => due n c k (on n (Nat.le_refl _))

/-- A local sequence of grants suffices to reach any requested phase.
No other actor is quantified in this lemma. -/
theorem localCount (paid : ∀ t, n ≤ t → ∃ i, t ≤ i ∧ g i = some a)
    (lo : pc g a n ≤ j) : ∃ i, n ≤ i ∧ pc g a i = j ∧ g i = some a := by
  induction lo with
  | refl => exact Demand.depart (paid n (Nat.le_refl _))
  | @step t _ ih =>
    obtain ⟨i,le,atT,tag⟩ := ih
    have next : pc g a (i+1) = t+1 := by rw [pc,ite_eq_left tag,atT]
    have h := Nat.le_succ_of_le le
    obtain ⟨r,ge,same,move⟩ := Demand.depart (paid (i+1) h)
    exact ⟨r,Nat.le_trans h ge,same.trans next,move⟩

theorem visit (due : PersistentAsk v g) (on : ∀ i, n ≤ i → Request v i c k) :
    let a := Grant.owner c k
    ∃ i, n ≤ i ∧ g i = some a ∧ slot g a i = Grant.cellOf k ∧
      pc g a i < pc g a n + (phases a.1 a.2).length ∧ pc g a i < pc g a n + 3 := by
  intro a
  have pay (t) (le : n ≤ t) : ∃ i, t ≤ i ∧ g i = some a :=
    due t c k (fun i ge => on i (Nat.le_trans le ge))
  have mem : Grant.cellOf k ∈ phases a.1 a.2 := (identify (on n (Nat.le_refl _))).1
  obtain ⟨j,lo,hi,cell⟩ := Demand.near mem (pc g a n)
  obtain ⟨i,ge,eq,tag⟩ := localCount pay lo
  refine ⟨i,ge,tag,?_,?_,?_⟩
  · rw [slot,eq,cell]
  · rw [eq]
    exact hi
  · rw [eq]
    exact Nat.lt_of_lt_of_le hi (Nat.add_le_add_left (Demand.bound a) _)

#assert_proof_axioms fromPrefix
#assert_proof_axioms active
#assert_proof_axioms identify
#assert_proof_axioms issued
#assert_proof_axioms charged
#assert_proof_axioms single
#assert_proof_axioms recurring
#assert_proof_axioms persistent
#assert_proof_axioms localCount
#assert_proof_axioms visit
end Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Head
