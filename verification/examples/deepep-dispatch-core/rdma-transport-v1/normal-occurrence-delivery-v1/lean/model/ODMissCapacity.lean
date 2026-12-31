import ODMissPolicy
import ODMissUniform

/-! A single counter capacity for the whole given trace. The bound is
per trace and counts effective misses, not elapsed ticks. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
open CommVerify.EventGraph (Execution)
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000
variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}

def Accepts (v : Pair.Trace B) (b : Nat) : Prop :=
  ∀ c, Admitted (v.channel c) (fun _ _ => b)

theorem count_le (f : Nat → Bool) (n : Nat) : count f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [count]
    split <;> omega

theorem accepted (v : Pair.Trace B) :
    (∃ b, Accepts v b) ↔ Bounded v := by
  constructor
  · rintro ⟨b,all⟩ c w l
    exact ⟨b,(admitted_iff _ _).mp (all c) w l⟩
  intro bd
  obtain ⟨b,tail⟩ := uniform bd
  refine ⟨b,fun c => (admitted_iff _ _).mpr ?_⟩
  intro w l
  apply (budget_iff _ _).mpr
  intro i hit
  have before : i < b := by
    apply Nat.lt_of_not_ge
    intro ge
    have exactValue := congrFun (congrFun (tail i ge c) w) l
    exact ((event_iff _ _ _ _).mp hit).2 exactValue
  exact Nat.lt_of_le_of_lt (count_le _ _) before

theorem retirement (s : Stream v X) :
    (∃ b, Accepts v b) ↔ RetireSources v X :=
  (accepted v).trans (retire_iff s).symm

theorem serve (s : Stream v X) {b : Nat} (h : Accepts v b) :
    RetireSources v X ∧ Arrivals v X ∧ OneAck v X ∧ Refresh v X :=
  service s ((accepted v).mp ⟨b,h⟩)

#assert_proof_axioms count_le
#assert_proof_axioms accepted
#assert_proof_axioms retirement
#assert_proof_axioms serve
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
