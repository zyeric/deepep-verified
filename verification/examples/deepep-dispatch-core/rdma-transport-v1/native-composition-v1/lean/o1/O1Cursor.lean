import ControlOrder
import F2Batch

/-! The three counters are read from the real N9 owner on B's original offer
clock. A skipped record advances the decision counter without issuing a copy. -/
namespace Q1.Progress.Output
open N9.ForwarderBatch (Inputs State Event Step Batch)
open N9.CoordinatorWindow (decided hits routeConservation)
open ForwardCredit (View view Change)
open Extra.Fifo (Cross once)
variable {a : Input} (u : Run a) (d : D) (r : R) (s : S)

def seen (n : Nat) := (view s (u.owner d r n)).inspected
def chose (n : Nat) := (view s (u.owner d r n)).copied
def closed (n : Nat) := (view s (u.owner d r n)).safe
def issued (n : Nat) := (u.owner d r n).nvlTail
def posted (n : Nat) := (u.owner d r n).nvlPublished
def taken (n : Nat) := ((u.state n).endp d r).window.done

theorem choice (n : Nat) : chose u d r s n = decided (u.owner d r n) s := by
  unfold chose
  cases phase : (u.owner d r n).phase <;>
    simp [view,View.copied,decided,phase,N9.ForwarderBatch.setSource]
  all_goals split <;> simp

theorem sum (n : Nat) :
    issued u d r n =
      hits (a.cfg d r) 0 (chose u d r 0 n) + hits (a.cfg d r) 1 (chose u d r 1 n) := by
  rw [choice,choice]
  exact routeConservation ((u.sound n).endp d r).reached

theorem limits (n : Nat) :
    closed u d r s n ≤ chose u d r s n ∧ chose u d r s n ≤ seen u d r s n ∧
      seen u d r s n ≤ a.total d s := by
  have h := N9.ForwarderBatch.inspected_prefix_bound
    (N9.ForwarderBatch.reached_invariant ((u.sound n).endp d r).reached) s
  rw [a.size] at h
  refine ⟨Nat.le_add_right _ _,?_,Nat.le_trans (Nat.le_of_eq (ForwardCredit.fields _ _).2.2) h⟩
  unfold chose seen
  generalize view s (u.owner d r n) = z
  cases z with
  | mk _ _ phase _ => cases phase <;> simp [View.inspected,View.copied]

theorem change (n : Nat) :
    let v := view s (u.owner d r n)
    let w := view s (u.owner d r (n+1))
    v = w ∨ ∃ e, u.event d r n = some e ∧ Change (a.cfg d r) s v e w := by
  cases h : u.event d r n with
  | none => exact .inl (congrArg (view s) (u.ignored h).symm)
  | some e => exact .inr ⟨e,rfl,ForwardCredit.project (a.formed d r)
      ((u.sound n).endp d r).reached (u.emitted h) s⟩

def Increasing (f : Nat → Nat) := ∀ i j, i ≤ j → f i ≤ f j

theorem grow {f : Nat → Nat} (step : ∀ i, f i ≤ f (i+1)) : Increasing f := by
  intro i j ij
  induction ij with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (step _)

theorem monotone : Increasing (seen u d r s) ∧ Increasing (chose u d r s) ∧
    Increasing (closed u d r s) := by
  have delta {v w : View} {e : Event} (h : Change (a.cfg d r) s v e w) :
      v.inspected ≤ w.inspected ∧ v.copied ≤ w.copied ∧ v.safe ≤ w.safe := by
    cases h <;> simp_all [View.inspected,View.copied]
  have step (n) : seen u d r s n ≤ seen u d r s (n+1) ∧
      chose u d r s n ≤ chose u d r s (n+1) ∧ closed u d r s n ≤ closed u d r s (n+1) := by
    rcases change u d r s n with eq | ⟨_,_,edge⟩
    · simp [seen,chose,closed,eq]
    · exact delta edge
  exact ⟨grow fun i => (step i).1,grow fun i => (step i).2.1,grow fun i => (step i).2.2⟩

theorem issuedMono : Increasing (issued u d r) := by
  intro i j h
  rw [sum,sum]
  exact Nat.add_le_add (Forward.hits_mono _ _ ((monotone u d r 0).2.1 i j h))
    (Forward.hits_mono _ _ ((monotone u d r 1).2.1 i j h))

theorem postedMono : Increasing (posted u d r) := by
  intro i j h
  unfold posted Run.owner
  rw [← ((u.sound i).endp d r).equal,← ((u.sound j).endp d r).equal]
  exact ((u.grows h).port d r).tail

theorem takenMono : Increasing (taken u d r) :=
  fun _ _ h => ((u.grows h).port d r).done

theorem observed (n) : taken u d r n ≤ posted u d r n := by
  have e := (u.sound n).endp d r
  exact Nat.le_trans (N9.Batching.reachable (a.policy_valid d r) e.ring).observed
    (Nat.le_of_eq e.equal)

variable {u d r s} {i j n q slot : Nat}

theorem crosses {f : Nat → Nat} (mono : Increasing f) (c : Cross f i q)
    (h : q < f n) : i < n :=
  Nat.lt_of_not_ge fun le => Nat.not_lt_of_ge (Nat.le_trans (mono n i le) c.1) h

theorem copyStep (log : u.event d r i = some (.copyToNvl s q slot)) :
    (a.cfg d r).routed s q = true ∧ chose u d r s i = q ∧
    chose u d r s (i+1) = q+1 ∧ seen u d r s i = q+1 ∧ closed u d r s i = q ∧
    slot = issued u d r i % 4 ∧ issued u d r (i+1) = issued u d r i + 1 := by
  have h {x y : State} (step : Step (a.cfg d r) x (.copyToNvl s q slot) y) :
      (a.cfg d r).routed s q = true ∧ (view s x).copied = q ∧
      (view s y).copied = q+1 ∧ (view s x).inspected = q+1 ∧ (view s x).safe = q ∧
      slot = x.nvlTail % 4 ∧ y.nvlTail = x.nvlTail + 1 := by
    cases step with
    | copy phase on =>
      simp [on,view,phase,State.selected,Batch.select,View.copied,View.inspected,Input.cfg] at *
  exact h (u.emitted log)

structure Copy (u : Run a) (d : D) (r : R) (s : S) (q j i : Nat) : Prop where
  event : u.event d r i = some (.copyToNvl s q (j%4))
  index : issued u d r i = j

namespace Copy
variable (h : Copy u d r s q j i)
include h
theorem input : Cross (chose u d r s) i q := by
  obtain ⟨_,p,k,_⟩ := copyStep h.event
  exact ⟨Nat.le_of_eq p,by rw [k]; omega⟩
theorem output : Cross (issued u d r) i j := by
  have e := (copyStep h.event).2.2.2.2.2.2
  exact ⟨Nat.le_of_eq h.index,by rw [e,h.index]; omega⟩
theorem hit : (a.cfg d r).routed s q = true := (copyStep h.event).1
theorem range : q < a.total d s :=
  Nat.lt_of_lt_of_le h.input.2 (Nat.le_trans (limits u d r s _).2.1 (limits u d r s _).2.2)
theorem sameInput {j' i'} (k : Copy u d r s q j' i') : i = i' ∧ j = j' := by
  have eq := once (monotone u d r s).2.1 h.input k.input
  subst i'
  exact ⟨rfl,h.index.symm.trans k.index⟩
theorem sameOutput {s' q' i'} (k : Copy u d r s' q' j i') :
    i = i' ∧ s = s' ∧ q = q' := by
  have eq := once (issuedMono u d r) h.output k.output
  subst i'
  have both := Option.some.inj (h.event.symm.trans k.event)
  cases both
  exact ⟨rfl,rfl,rfl⟩
end Copy

#assert_proof_axioms sum
#assert_proof_axioms Copy.sameOutput
#assert_proof_axioms Copy.sameInput
end Q1.Progress.Output
