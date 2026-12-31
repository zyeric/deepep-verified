import ODIssuedScan

/-! Positions of row probes inside one iteration of a single coordinator.
A grant can be separated from the next by arbitrarily many other ticks.
No fairness or bound on delays is used. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep.Issued
open Q1.OccurrenceDelivery.SourceCall.Retry
open Q1.Progress.Evening (AtRead)
open Viability (phase blank)
open N9.CoordinatorWindow.Projected (activeLane)
open CommVerify.EventGraph (Execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 5100000

variable {B : Launch} {v : Pair.Trace B} {g : Crew.Dispatch} {c d : D} {i j : Nat}
    {l : L} {r : R} {X : Execution Pulse.Node Nat}


abbrev Reads := D → D → Nat → R → L → Prop

def Before (g : Crew.Dispatch) (c d : D) (i j : Nat) (r : R) : Prop :=
  j < i ∧ g j = some (coord c d) ∧ count g c d j % 17 = 2*r.val ∧
    count g c d j / 17 = count g c d i / 17

def Quiet (g : Crew.Dispatch) (p : Reads) (c d : D) (i : Nat) (l : L) : Prop :=
  ∀ j r, Before g c d i j r → ¬ p c d j r l

def This (g : Crew.Dispatch) (p : Reads) (c d : D) (i : Nat) (l : L) : Prop :=
  ∀ r : R, g i = some (coord c d) → count g c d i % 17 = 2*r.val → ¬ p c d i r l

variable {p : Reads}

theorem countMono (g : Crew.Dispatch) (c d : D) (le : j ≤ i) :
    count g c d j ≤ count g c d i := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step i _ ih =>
    by_cases on : g i = some (coord c d)
    · rw [inc on]; exact Nat.le_succ_of_le ih
    rw [hold on]; exact ih

theorem countStrict (on : g j = some (coord c d)) (lt : j < i) :
    count g c d j < count g c d i := by
  have le := countMono g c d (j := j+1) (i := i) lt
  rw [inc on] at le
  exact le

theorem issuedUnique (a : g i = some (coord c d)) (b : g j = some (coord c d))
    (same : count g c d i = count g c d j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have := countStrict a lt; omega
  · exact eq
  have := countStrict b gt; omega

theorem issuedEarlier {k : Nat} (lt : k < count g c d i) :
    ∃ j, j < i ∧ g j = some (coord c d) ∧ count g c d j = k := by
  induction i with
  | zero => change k < 0 at lt; omega
  | succ i ih =>
    by_cases on : g i = some (coord c d)
    · rw [inc on] at lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|le
      · exact ⟨i,Nat.lt_succ_self _,on,eq.symm⟩
      obtain ⟨j,prev,h⟩ := ih le
      exact ⟨j,Nat.lt_succ_of_lt prev,h⟩
    rw [hold on] at lt
    obtain ⟨j,prev,h⟩ := ih lt
    exact ⟨j,Nat.lt_succ_of_lt prev,h⟩

theorem beforeIff (live : (reg v c d i).exited = false) :
    Before g c d i j r ↔ j < i ∧ Probe v g c d j r ∧
      count g c d j / 17 = count g c d i / 17 := by
  constructor
  · rintro ⟨lt,on,tag,k⟩
    exact ⟨lt,⟨on,liveBefore live (Nat.le_of_lt lt),tag⟩,k⟩
  rintro ⟨lt,hit,k⟩
  exact ⟨lt,hit.1,hit.2.2,k⟩

theorem beforeRow (here : Probe v g c d i r) {a : R} :
    (∃ j, Before g c d i j a) ↔ a.val < r.val := by
  have tag := here.2.2
  constructor
  · rintro ⟨j,lt,on,pos,k⟩
    have := countStrict on lt
    omega
  intro lt
  have bound : count g c d i / 17 * 17 + 2*a.val < count g c d i := by omega
  obtain ⟨j,before,on,index⟩ := issuedEarlier bound
  exact ⟨j,before,on,by omega,by omega⟩

theorem beforeUnique {k : Nat} (a : Before g c d i j r) (b : Before g c d i k r) :
    j = k := by
  obtain ⟨_,on,tag,same⟩ := a
  obtain ⟨_,on',tag',same'⟩ := b
  exact issuedUnique on on' (by omega)

theorem quietStep (same : count g c d (i+1) / 17 = count g c d i / 17) :
    Quiet g p c d (i+1) l ↔ Quiet g p c d i l ∧ This g p c d i l := by
  constructor
  · intro prev
    exact ⟨fun j r h => prev j r ⟨Nat.lt_succ_of_lt h.1,h.2.1,h.2.2.1,h.2.2.2.trans same.symm⟩,
      fun r on tag => prev i r ⟨Nat.lt_succ_self _,on,tag,same.symm⟩⟩
  rintro ⟨past,this⟩ j r ⟨lt,on,tag,k⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|before
  · exact this r on tag
  exact past j r ⟨before,on,tag,k.trans same⟩

theorem quietReset (next : count g c d i / 17 < count g c d (i+1) / 17) :
    Quiet g p c d (i+1) l := by
  rintro j r ⟨lt,_,_,k⟩
  have := countMono g c d (Nat.le_of_lt_succ lt)
  omega

#assert_proof_axioms beforeIff
#assert_proof_axioms beforeRow
#assert_proof_axioms beforeUnique
#assert_proof_axioms quietStep
#assert_proof_axioms quietReset
#print axioms beforeRow
#print axioms beforeUnique
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep.Issued
