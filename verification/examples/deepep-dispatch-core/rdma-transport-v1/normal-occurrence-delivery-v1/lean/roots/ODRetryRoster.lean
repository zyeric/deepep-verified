import ProgressChannels

/-! A shared cursor over the finite Q1 roster. The only eventuality refers
to the cursor. The comparison with the supplied offer is a one-tick test.
Unrequested slots, stuttering ticks and all lane samples remain free. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry
open Q1.Progress

variable {B : Launch} {v : Pair.Trace B} {p : Nat → Nat} {n t : Nat}

def Busy (v : Pair.Trace B) (i : Nat) : Prop :=
  ∃ c k, (v.state i c).waiting (B.slice c) k

structure Turns (v : Pair.Trace B) (p : Nat → Nat) : Prop where
  step : ∀ i, p (i+1) = p i ∨ p (i+1) = p i + 1
  advance : ∀ n, (∀ i, n ≤ i → Busy v i) → ∃ i, n ≤ i ∧ p (i+1) = p i + 1
  issue : ∀ i, p (i+1) = p i + 1 → ∀ c k,
    cycle (Pair.order B) (0,.idle) (p i) = (c,k) →
    (v.state i c).waiting (B.slice c) k →
    (v.offer i).channel = c ∧ (v.offer i).offer.site = k

/-- Pick an actual increment out of the current position, even when
the progress witness happened to name a later increment. -/
theorem Turns.leave (h : Turns v p) (work : ∀ i, n ≤ i → Busy v i) :
    ∃ i, n ≤ i ∧ p i = p n ∧ p (i+1) = p i + 1 := by
  obtain ⟨j,le,go⟩ := h.advance n work
  have earlier : p j = p n ∨ ∃ i, n ≤ i ∧ p i = p n ∧ p (i+1) = p i + 1 := by
    clear go
    induction le with
    | refl => exact .inl rfl
    | @step i hi ih =>
      rcases ih with same | done
      · rcases h.step i with stay | move
        · exact .inl (stay.trans same)
        · exact .inr ⟨i,hi,same,move⟩
      · exact .inr done
  exact earlier.elim (fun same => ⟨j,le,same,go⟩) id

/-- Every later absolute roster position is crossed at a real tick.
No bound on the delay between two crossings is assumed. -/
theorem Turns.cross (h : Turns v p) (work : ∀ i, n ≤ i → Busy v i) (ge : p n ≤ t) :
    ∃ i, n ≤ i ∧ p i = t ∧ p (i+1) = p i + 1 := by
  induction ge with
  | refl => exact h.leave work
  | @step j _ ih =>
    obtain ⟨i,le,atJ,go⟩ := ih
    have lo : n ≤ i+1 := Nat.le_succ_of_le le
    obtain ⟨r,hr,same,move⟩ :=
      h.leave (n := i+1) (fun a ha => work a (Nat.le_trans lo ha))
    exact ⟨r,Nat.le_trans lo hr,same.trans (go.trans (congrArg Nat.succ atJ)),move⟩

/-- Continuous waiting implies raw service in the original trace,
including the target channel and the site before projection. -/
theorem Turns.hit (h : Turns v p) (c : D) (k : Site) (n : Nat)
    (wait : ∀ i, n ≤ i → (v.state i c).waiting (B.slice c) k) :
    ∃ i, n ≤ i ∧ (v.offer i).channel = c ∧ (v.offer i).offer.site = k := by
  have member : (c,k) ∈ Pair.order B := List.mem_flatMap.mpr
    ⟨c,List.mem_finRange _,List.mem_map.mpr ⟨k,listed (wait n (Nat.le_refl _)),rfl⟩⟩
  obtain ⟨j,hj,key⟩ := repeats (0,.idle) member (p n)
  obtain ⟨i,le,same,go⟩ := h.cross (n := n) (fun a ha => ⟨c,k,wait a ha⟩) hj
  rw [← same] at key
  exact ⟨i,le,h.issue i go c k key (wait i le)⟩

theorem turnsOfOrder (order : ∀ i, ((v.offer i).channel,(v.offer i).offer.site) =
    cycle (Pair.order B) (0,.idle) i) : Turns v id := by
  refine ⟨fun _ => .inr rfl,fun n _ => ⟨n,Nat.le_refl _,rfl⟩,?_⟩
  intro i _ c k eq _
  exact Prod.mk.inj ((order i).trans eq)

theorem roundTurns {x : Pair.State} (hx : Pair.Reach B x) :
    Turns (Pair.round hx) id :=
  turnsOfOrder (fun _ => rfl)

#assert_proof_axioms Turns.leave
#assert_proof_axioms Turns.cross
#assert_proof_axioms Turns.hit
#assert_proof_axioms turnsOfOrder
#assert_proof_axioms roundTurns
end Q1.OccurrenceDelivery.SourceCall.Retry
