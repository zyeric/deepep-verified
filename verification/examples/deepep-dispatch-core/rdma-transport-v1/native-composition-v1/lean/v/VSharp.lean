import VLimits
import VForced

namespace Q1.Progress.Viability.Tight
open CreditBridge CreditBridge.Lift

/-- Only reader 7 remains unretired. Lane 30 reads an old flag at row 0. -/
def offer (i : Nat) : Attempt :=
  if h : i < 7 then fresh (.run 0 ⟨i,by omega⟩)
  else ⟨.scan 0,fun l => if i = 7 ∧ l = 30 then some 0 else none⟩

def long : Run SplitVote.input := driveRun .initial offer

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem attains :
    Prepared .fresh (long.state 8) 0 ∧
    (repair .fresh (long.state 8) 0).length = 14 ∧
    (repair .history (long.state 8) 0).length = 2 := by decide +kernel

theorem fits : Reads long 0 8 := by
  intro i hi
  by_cases lt : i < 7
  · refine Lift.latest long 0 rfl (n := 7) ?_ i lt
    intro j hj
    apply nowAt (k := .run 0 ⟨j,by omega⟩)
    change offer j = _
    simp [offer,hj]
  have eq : i = 7 := by omega
  subst i
  constructor
  · rintro s w ⟨t,site,_⟩
    have here : long.site 7 = .scan 0 := rfl
    rw [here] at site
    contradiction
  · intro s r ask
    have isFlag : (long.state 7).asks SplitVote.input
        (N9.CoordinatorWindow.Projected.activeLane s) (long.site 7) = some (.retired 0 0) := rfl
    rw [isFlag] at ask
    cases ask
  · intro _ _ atEnd
    have start : (board long 0 7).cursor = 0 := rfl
    omega

theorem viable : Viable .fresh long 0 8 ∧ Viable .history long 0 8 :=
  ⟨⟨fits,attains.1⟩,weaken ⟨fits,attains.1⟩⟩

#assert_proof_axioms attains
#assert_proof_axioms viable
end Q1.Progress.Viability.Tight
