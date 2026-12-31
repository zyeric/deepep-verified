import ODWorkerStep

/-! Each actor owns its own cyclic phase and advances on a grant,
even on an empty poll. The grant trace can mix the channels arbitrarily.
Recurrence contains no Q1 world, waiting predicate, site or outcome. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Crew
open Q1.Progress
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

abbrev Dispatch := Nat → Option Actor

def pc (d : Dispatch) (a : Actor) : Nat → Nat
  | 0 => 0
  | i+1 => if d i = some a then pc d a i + 1 else pc d a i

def slot (d : Dispatch) (a : Actor) (i : Nat) :=
  cycle (phases a.1 a.2) (.instruction (.scan 0)) (pc d a i)

def select (B : Launch) (x : Pair.State) (d : Dispatch) (i : Nat) : D × Site :=
  match d i with
  | none => (0,.idle)
  | some a => (a.1,resolve (B.slice a.1) (x a.1) (slot d a i))

def Follows {B : Launch} (v : Pair.Trace B) (d : Dispatch) : Prop :=
  ∀ i, ((v.offer i).channel,(v.offer i).offer.site) = select B (v.state i) d i

def Recurs (d : Dispatch) : Prop :=
  ∀ a n, ∃ i, n ≤ i ∧ d i = some a

variable {d : Dispatch} {B : Launch} {v : Pair.Trace B}

theorem leave (live : Recurs d) (a : Actor) (n : Nat) :
    ∃ i, n ≤ i ∧ pc d a i = pc d a n ∧ d i = some a := by
  obtain ⟨j,le,go⟩ := live a n
  have earlier : pc d a j = pc d a n ∨
      ∃ i, n ≤ i ∧ pc d a i = pc d a n ∧ d i = some a := by
    clear go
    induction le with
    | refl => exact .inl rfl
    | @step i hi ih =>
      rcases ih with same | done
      · by_cases yes : d i = some a
        · exact .inr ⟨i,hi,same,yes⟩
        · exact .inl (by rw [pc,ite_eq_right yes,same])
      · exact .inr done
  exact earlier.elim (fun same => ⟨j,le,same,go⟩) id

theorem cross (live : Recurs d) (a : Actor) {n t : Nat} (lo : pc d a n ≤ t) :
    ∃ i, n ≤ i ∧ pc d a i = t ∧ d i = some a := by
  induction lo with
  | refl => exact leave live a n
  | @step j _ ih =>
    obtain ⟨i,le,atJ,go⟩ := ih
    have next : pc d a (i+1) = j+1 := by rw [pc,ite_eq_left go,atJ]
    obtain ⟨r,hr,same,move⟩ := leave live a (i+1)
    exact ⟨r,Nat.le_trans (Nat.le_succ_of_le le) hr,same.trans next,move⟩

theorem visit (live : Recurs d) (a : Actor) (cell : Cell)
    (mem : cell ∈ phases a.1 a.2) (n : Nat) :
    ∃ i, n ≤ i ∧ d i = some a ∧ slot d a i = cell := by
  obtain ⟨t,ht,key⟩ := repeats (.instruction (.scan 0)) mem (pc d a n)
  obtain ⟨i,le,eq,go⟩ := cross live a ht
  exact ⟨i,le,go,by rw [slot,eq,key]⟩

/-- A stuck observer would name one continuously waiting site. Its
assigned phase eventually runs in the original trace, a contradiction. -/
theorem ticks (steps : Follows v d) (live : Recurs d) : Watch.Ticks v := by
  intro n
  apply Classical.byContradiction
  intro stop
  have fixed : ∀ i, n ≤ i → Watch.counter v i = Watch.counter v n := by
    intro i le
    induction le with
    | refl => rfl
    | @step j hj ih =>
      rcases Watch.step v j with stay | go
      · exact stay.trans ih
      · exact False.elim (stop ⟨j,hj,go⟩)
  have failed := Watch.stays v fixed
  let ck := Watch.target B (Watch.counter v n)
  have on (i) (hi : n ≤ i) : (v.state i ck.1).waiting (B.slice ck.1) ck.2 :=
    (failed i hi).1
  have nz : ck.2 ≠ .idle := by
    intro eq
    have hh := on n (Nat.le_refl _)
    rw [eq] at hh
    exact hh
  obtain ⟨r,z,mem,resolveK⟩ := assigned ck.1 ck.2 nz
  obtain ⟨i,hi,now,sl⟩ := visit live (ck.1,r) z mem n
  have equal := resolveK (B.slice ck.1) (v.state i ck.1) ((v.channel ck.1).sound i) (on i hi)
  apply (failed i hi).2
  rw [steps i,select,now]
  change (ck.1,resolve (B.slice ck.1) (v.state i ck.1) (slot d (ck.1,r) i)) = ck
  rw [sl,equal]

theorem turns (steps : Follows v d) (live : Recurs d) : Turns v (Watch.counter v) :=
  Watch.ofTicks (ticks steps live)

theorem service (steps : Follows v d) (live : Recurs d) :
    ∀ c k n, (∀ i, n ≤ i → (v.state i c).waiting (B.slice c) k) →
      ∃ i, n ≤ i ∧ (v.offer i).channel = c ∧ (v.offer i).offer.site = k :=
  (turns steps live).hit

#assert_proof_axioms leave
#assert_proof_axioms cross
#assert_proof_axioms visit
#assert_proof_axioms ticks
#assert_proof_axioms turns
#assert_proof_axioms service
end Q1.OccurrenceDelivery.SourceCall.Retry.Crew
