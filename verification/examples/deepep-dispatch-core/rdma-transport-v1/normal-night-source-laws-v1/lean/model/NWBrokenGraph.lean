import NWWholeStep

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole

open CommVerify.EventGraph (Execution Consistent)
open Pulse (Node clock)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def badReady : Node := .put 0 (.ready 0 0) 0

/-- Preserve the original reads and coherence and adjoin only an initial
writer's causal self-loop. -/
def bad (X : Execution Node Nat) : Execution Node Nat :=
  { X with cause := fun a b => X.cause a b ∨ a = badReady ∧ b = badReady }

theorem badFields (X : Execution Node Nat) :
    (bad X).readsFrom = X.readsFrom ∧ (bad X).readValue = X.readValue ∧
      (bad X).coherence = X.coherence :=
  ⟨rfl,rfl,rfl⟩

theorem badCauseOfPositive (X : Execution Node Nat) {a b : Node}
    (pos : 0 < clock a) : (bad X).cause a b ↔ X.cause a b := by
  change (X.cause a b ∨ a = badReady ∧ b = badReady) ↔ X.cause a b
  refine ⟨?_,Or.inl⟩
  rintro (edge | ⟨atZero,_⟩)
  · exact edge
  · have impossible : (0 : Nat) < 0 := by
      rw [atZero] at pos
      exact pos
    exact (Nat.lt_irrefl _ impossible).elim

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}

theorem stepEdgesBadIff {c : D} {w : Word} {i j : Nat} {l : L} :
    StepEdges v (bad X) c w i l j ↔ StepEdges v X c w i l j := by
  unfold StepEdges
  dsimp only
  rw [badCauseOfPositive X (a := .put c w (j+1)) (b := .get c w i l) (Nat.succ_pos j)]

theorem allStepsBadIff : AllSteps v (bad X) ↔ AllSteps v X := by
  constructor
  · intro checks c w i l ask j
    exact stepEdgesBadIff.mp (checks c w i l ask j)
  · intro checks c w i l ask j
    exact stepEdgesBadIff.mpr (checks c w i l ask j)

private theorem activeBadReady (v : Pair.Trace B) : Active v badReady := by
  apply Or.inl
  exact ⟨Nat.le_refl _,fun i before => (Nat.not_lt_zero i before).elim⟩

theorem notWholeBad : ¬ Consistent (allIssues v) (visible v (bad X)) := by
  intro ok
  exact ok.causeIrrefl badReady
    ⟨activeBadReady v,activeBadReady v,Or.inr ⟨rfl,rfl⟩⟩

theorem notCutBad (n : Nat) : ¬ Consistent (issuer v n) (part v (bad X) n) := by
  intro ok
  have seen : Pulse.live v n n badReady :=
    activeLive (activeBadReady v) (Nat.zero_le n)
  exact ok.causeIrrefl badReady ⟨seen,seen,Or.inr ⟨rfl,rfl⟩⟩

theorem notStreamBad : ¬ Stream v (bad X) :=
  fun s => notCutBad 0 (s.cuts 0)

theorem badNeOfWhole (ok : Consistent (allIssues v) (visible v X)) : bad X ≠ X := by
  intro eq
  apply notWholeBad (v := v) (X := X)
  rw [eq]
  exact ok

#assert_proof_axioms badFields
#assert_proof_axioms allStepsBadIff
#assert_proof_axioms notWholeBad
#assert_proof_axioms notCutBad
#assert_proof_axioms notStreamBad
#assert_proof_axioms badNeOfWhole

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
