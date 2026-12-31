import AHRouted

/-! Direct theorem surface for an actual B Pair.Trace, a finite
World.tick replay, and the fair control client. See AHNecessary for
the converse and AHReportGap, AHCreditGap, AHEndGap for witnesses. -/
namespace Q1.Progress.CreditBridge
open Lift (Checked Exact Slice Stream Verdict)
variable {l : Launch} {a : Input} {x : World} {h : List Attempt}

/-- Bind directly to a channel replay. There is no assumption of
a valid F2 simulation supplied by the consumer. -/
theorem consume (c : D) {h : List Attempt} {x : World}
    (ran : CommVerify.replay (World.tick (l.slice c)) h (World.initial (l.slice c)) = some x) :
    Slice l c h x := Lift.checkedHistory c ran

theorem allCuts (v : Pair.Trace l) (cold : v.state 0 = Pair.initial l) (c : D) (n : Nat) :
    Verdict (v.channel c) c n := Lift.verdict _ (congrFun cold c) c n

/-- The completion clock belongs to the supplied paired run. Credit
safety remains available even on a prefix lacking exact F2 coverage. -/
theorem combined (v : Pair.Trace l) (cold : v.state 0 = Pair.initial l) (fair : v.Fair) :
    (∀ c n, Verdict (v.channel c) c n) ∧
    (∃ n, v.Finished n ∧ ∀ c d, Lift.Reads (v.channel c) d n → Lift.Achieved (v.channel c) c d n) ∧
    (∀ c d, Nonempty (Stream (v.channel c) c d) ↔ ∀ i, Lift.ReadAt (v.channel c) d i) := by
  obtain ⟨n,done,_,h⟩ := Lift.samePrefix v cold fair
  exact ⟨allCuts v cold,⟨n,done,h⟩,fun c d => Lift.streamIff _ (congrFun cold c) c d⟩

#assert_proof_axioms consume
#assert_proof_axioms allCuts
#assert_proof_axioms combined
#print axioms combined
end Q1.Progress.CreditBridge
