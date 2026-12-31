import ODMissPhaseCeiling
import ODMissCapacity

/-! Keep the original v and its original choices. A common launch
capacity still bounds each position separately. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
open CommVerify.EventGraph (Execution)
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

variable {B : Launch} {v : Pair.Trace B} {b z k : Nat} {X : Execution Pulse.Node Nat}

theorem acceptsOfPhases (h : ∀ c w l, PhaseLimit v c w l z k) :
    Accepts v (z + k * launchCeiling B) := by
  intro c
  apply (admitted_iff _ _).mpr
  intro w l n
  apply Nat.le_trans ((h c w l).budget n)
  exact Nat.add_le_add (Nat.le_refl z) (Nat.mul_le_mul_left k
    (Nat.le_trans (Nat.sub_le _ _) (ceiling_le_launch B c w)))

theorem acceptsOfPositive (seed : SeedCoverage v) (h : ∀ c w l, PositiveLimit v c w l k) :
    Accepts v (k * launchCeiling B) := by
  have ok := acceptsOfPhases (fun c w l => (h c w l).withSeed seed)
  rw [Nat.zero_add] at ok
  exact ok

theorem servesOfPositive (s : Stream v X) (h : ∀ c w l, PositiveLimit v c w l k) :
    Accepts v (k * launchCeiling B) ∧
    RetireSources v X ∧ Arrivals v X ∧ OneAck v X ∧ Refresh v X := by
  have ok := acceptsOfPositive (SeedCoverage.ofHistory s.history) h
  exact ⟨ok,serve s ok⟩

/-- A total cap b can be reused as each local quota. The converse
above allows one separate charge per strict increase. -/
theorem phasesOfAccepts (ok : Accepts v b) (c : D) (w : Word) (l : L) :
    PhaseLimit v c w l b b := by
  intro p _ i pi same ask fail
  have hit : event (v.channel c) w l i = true := by
    apply (event_iff _ _ _ _).mpr
    refine ⟨ask,?_⟩
    intro current
    exact fail ((offersAt_iff ask pi).mpr (Nat.le_of_eq (same.trans current.symm)))
  have cap : ∀ n, count (event (v.channel c) w l) n ≤ b :=
    (admitted_iff _ _).mp (ok c) w l
  have room := (budget_iff _ b).mp cap i hit
  rw [ite_self]
  exact Nat.lt_of_lt_of_le room (Nat.le_add_left _ _)

theorem phases_iff_bounded (v : Pair.Trace B) :
    (∃ k, ∀ c w l, PhaseLimit v c w l k k) ↔ Bounded v := by
  constructor
  · rintro ⟨k,h⟩
    exact (accepted v).mp ⟨_,acceptsOfPhases h⟩
  intro bd
  obtain ⟨b,ok⟩ := (accepted v).mpr bd
  exact ⟨b,phasesOfAccepts ok⟩

#assert_proof_axioms acceptsOfPhases
#assert_proof_axioms acceptsOfPositive
#assert_proof_axioms servesOfPositive
#assert_proof_axioms phasesOfAccepts
#assert_proof_axioms phases_iff_bounded
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
