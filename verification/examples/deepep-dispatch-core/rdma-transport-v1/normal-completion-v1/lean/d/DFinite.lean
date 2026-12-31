import DProviders
import DClock
import BTerminal

/-! A *single* given terminal prefix suffices. A finished endpoint
does not issue further asks, even with completely arbitrary offers.
The streams are on the original trace, including its actual suffix. -/
namespace Q1.Progress.Output.Dispatch
open CreditBridge.Lift
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}

theorem tailRead {a : Input} {u : Run a} {i : Nat}
    (complete : Complete a (u.cut n)) (ge : n ≤ i) (d : D) : ReadAt u d i := by
  have done : Complete a (u.cut i) := by
    rw [Run.cut,u.stays complete i ge]
    exact complete
  constructor
  · rintro s w ⟨t,_,_,waiting,_⟩
    exact False.elim (Native.Joint.noWaiting (u.sound i) done _ waiting)
  · intro s r ask
    rw [Extra.noRead (u.sound i) done] at ask
    contradiction
  · intro _ openAt
    exact False.elim (Bool.false_ne_true (openAt.symm.trans (done.exited d)))

theorem terminalFair (done : Done v n) : v.Fair :=
  fun c => Native.Joint.fairAfter (done c)

theorem endpoints_iff (done : Done v n) :
    Endpoints v ↔ ∀ c d, Reads (v.channel c) d n := by
  constructor
  · exact fun h c d i _ => h c d i
  · intro h c d i
    by_cases inside : i < n
    · exact h c d i inside
    exact tailRead (done c) (Nat.le_of_not_lt inside) d

theorem finite_iff (cold : v.state 0 = Pair.initial B) (done : Done v n) :
    Nonempty (Streams v) ↔ ∀ c d, Reads (v.channel c) d n :=
  (streams_iff cold (terminalFair done)).trans (endpoints_iff done)

theorem viable_iff (cold : v.state 0 = Pair.initial B) (done : Done v n) :
    (∀ k, Viability.PairTest .history v (fun _ _ => true) k) ↔
      ∀ c d, Reads (v.channel c) d n :=
  (allCuts_iff cold (terminalFair done)).trans (endpoints_iff done)

theorem retained (h : Q1.Progress.Evening.Provider v n) (finish : v.Finished n) :
    Cut v n ∧ (∀ k, Viability.PairTest .history v (fun _ _ => true) k) ∧
      ∃ tr : Streams v, ∀ c d, let y := (tr c d).point n
        Completed (v.channel c) c d n y.atCut y.frames := by
  have cut := atCut h.cold finish
  obtain ⟨tr⟩ := (finite_iff h.cold finish.complete).mpr h.histories
  exact ⟨cut,(viable_iff h.cold finish.complete).mpr h.histories,tr,clocked cut tr⟩

#assert_proof_axioms tailRead
#assert_proof_axioms terminalFair
#assert_proof_axioms endpoints_iff
#assert_proof_axioms finite_iff
#assert_proof_axioms viable_iff
#assert_proof_axioms retained
#print axioms retained
end Q1.Progress.Output.Dispatch
