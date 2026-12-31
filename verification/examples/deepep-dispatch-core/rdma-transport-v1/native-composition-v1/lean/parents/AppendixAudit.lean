import CellClient

/-! Single root for the post-freeze clients only. -/
namespace Q1.Progress.Extra

open Window

theorem recorded :
    let b := Routed.recorded
    let v := Pair.client b
    (∀ c, Window.Fair (v.channel c)) ∧ ∃ j, v.Finished j ∧
      ∀ c d s, Payment v c d s j 0 ∧
      ∀ t, t+4 < Routed.bySource c d s → Payment v c d s j t := by
  obtain ⟨fair,j,done,payment⟩ := Window.client Routed.recorded
  refine ⟨fair,j,done,fun c d s => ?_⟩
  obtain ⟨count,more⟩ := Routed.demands c d s
  exact ⟨payment c d s 0 more,fun t lt => payment c d s t (by rwa [count])⟩

/-- Finite observations of the same shape can be arbitrarily long on a
finishing run. The separate infinite counterexample misses exactly one
row's conditional response. -/
theorem finiteAndInfinite (c : D) (budget : Nat) :
    let b := Routed.recorded.slice c
    let bad := Reports.trace b
    (Shared bad ∧ (∀ d r, VoteAt bad d r) ∧
      ∀ d r s, Window.ColumnMiss bad d r s ↔ d = 0 ∧ r = 1 ∧ s = 0) ∧
    ∃ good : Run b, good.state 0 = World.initial b ∧ Window.Fair good ∧
      JointRetry good 18 ∧ ∃ start j, 18*(start+budget) < j ∧
      Reports.Delayed good budget start ∧ Complete b (good.cut j) ∧
      (∀ d r, good.Account d r j) ∧
      CommVerify.replay (World.tick b) ((List.range j).map good.offer) (World.initial b) =
        some (good.state j) := by
  have big := (Routed.demands c 0 0).2
  obtain ⟨good,init,_,fair,joint,window⟩ := Reports.long big budget
  exact ⟨counterIssue big,good,init,ofOriginal fair,joint,window⟩

#assert_proof_axioms recorded
#assert_proof_axioms finiteAndInfinite
#assert_proof_axioms Window.Fair.completes
#assert_proof_axioms Window.characterize
#assert_proof_axioms Window.pair
#assert_proof_axioms Window.counterExit
#assert_proof_axioms Fifo.order
#assert_proof_axioms noBound
#assert_proof_axioms zero_iff
#assert_proof_axioms sharp
#assert_proof_axioms loadSeparation
#assert_proof_axioms Local.progress
#assert_proof_axioms scalarFinish
#assert_proof_axioms Submit.partialSample
#assert_proof_axioms Reports.real
#assert_proof_axioms Rows.real
#assert_proof_axioms Rows.onlyExit
#assert_proof_axioms Reports.obstruction
#assert_proof_axioms Checkpoint.actualFlag
#assert_proof_axioms Window.actual
#assert_proof_axioms Window.shortFinish
#assert_proof_axioms Window.iff_fair

#check scalarFinish
#check Local.progress
#check Window.Fair.completes
#check Window.Fair.service
#check Window.shortFinish
#check Window.iff_fair
#check Window.pair
#check Window.eachSource
#check Window.characterize
#check Window.counterExit
#check Window.counterIssue
#check Checkpoint.actualFlag
#check Window.actual
#check Rows.real
#check Rows.onlyExit
#check Reports.real
#check Reports.obstruction
#check Reports.long
#check JointRetry.cells
#check loadSeparation
#check zero_iff
#check sharp
#check Fifo.all
#check Fifo.order
#check recorded
#check finiteAndInfinite

#print axioms Window.Fair.completes
#print axioms Window.characterize
#print axioms Local.progress
#print axioms Window.pair
#print axioms Window.counterExit
#print axioms Window.counterIssue
#print axioms Fifo.order
#print axioms zero_iff
#print axioms recorded
#print axioms finiteAndInfinite
end Q1.Progress.Extra
