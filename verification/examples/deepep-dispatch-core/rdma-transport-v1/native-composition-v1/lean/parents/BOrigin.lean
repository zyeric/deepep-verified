import BSplice

/-! A non-cold suffix inherits safety at the shifted clock and progress
at its own clock. Historical witnesses are for the trace with the original
prefix attached. They can precede the start of the suffix. -/
namespace Q1.Progress.Native.Joint
variable {B : Launch} {v w : Pair.Trace B} {p : List Choice} {i : Nat} {c : D}

theorem Joined.liftStep (e : Joined p v w) (move : Effective v c i) :
    Advance w c (p.length+i) := by
  apply advance e.cold
  have eq := (e.channel c).cuts
  refine ⟨by rw [e.offer]; exact move.chosen, (w.channel c).mono _,?_,?_⟩
  · change (w.channel c).cut (p.length+(i+1)) ≠ _
    rw [eq,eq]
    exact move.strict
  · intro other ne
    change w.state (p.length+(i+1)) other = _
    rw [e.state,e.state]
    exact move.isolated other ne

theorem Joined.advanceFrom (e : Joined p v w) (fair : v.Fair) (c : D) (n : Nat)
    (off : ¬ Complete (B.slice c) ((v.channel c).cut n)) :
    ∃ i, n ≤ i ∧ (∀ j, n ≤ j → j ≤ i → (v.channel c).cut j = (v.channel c).cut n) ∧
      Effective v c i ∧ Chosen v c i ∧ Advance w c (p.length+i) := by
  obtain ⟨i,le,before,edge⟩ := active v fair c n off
  exact ⟨i,le,before,edge,engaged edge,e.liftStep edge⟩

theorem Joined.replay (e : Joined p v w) (n : Nat) :
    CommVerify.replay (Pair.tick B) (tape v.offer n) (v.state 0) = some (v.state n) := by
  have whole := (e.safety n).1
  have earlier := (e.safety 0).1
  simp only [tape,List.range_zero,List.map_nil,List.append_nil] at earlier
  exact (concat earlier _).symm.trans whole

theorem Joined.finish (e : Joined p v w) (fair : v.Fair) :
    Continuation B p (v.state 0) w := by
  have saved := e.same 0
  simp only [Nat.add_zero,tape,List.range_zero,List.map_nil,List.append_nil] at saved
  have wf := e.fair.mpr fair
  refine ⟨saved,e.state 0,wf,contract w e.cold wf,?_⟩
  obtain ⟨k,allDone⟩ := e.stays fair
  refine ⟨p.length+(k+1),tape v.offer (k+1),by omega,?_,e.same _,?_,(allDone _ (Nat.le_succ _)).1⟩
  · intro nil
    have len := congrArg List.length nil
    rw [tape_length,List.length_nil] at len
    omega
  · rw [e.state]
    exact e.replay _

theorem knownPast (prior : Global B p (v.state 0)) :
    Joined p v (splice p v) ∧
      (∀ n, AtTime (splice p v) (p.length+n)) ∧
      (v.Fair → Continuation B p (v.state 0) (splice p v)) := by
  have eq := joinRun prior
  exact ⟨eq,fun n => (eq.safety n).2.2,eq.finish⟩

theorem somePast (v : Pair.Trace B) :
    ∃ p, Global B p (v.state 0) ∧ Joined p v (splice p v) ∧
      (∀ n, AtTime (splice p v) (p.length+n)) ∧
      (v.Fair → Continuation B p (v.state 0) (splice p v)) := by
  obtain ⟨p,origin⟩ := globalReach.mp v.origin
  exact ⟨p,origin,knownPast origin⟩

#assert_proof_axioms Joined.liftStep
#assert_proof_axioms Joined.advanceFrom
#assert_proof_axioms Joined.replay
#assert_proof_axioms Joined.finish
#assert_proof_axioms knownPast
#assert_proof_axioms somePast
end Q1.Progress.Native.Joint
