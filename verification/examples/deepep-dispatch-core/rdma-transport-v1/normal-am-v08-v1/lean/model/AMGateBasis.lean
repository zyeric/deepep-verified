import AMNecessaryOne

/-! Candidate inequalities for one clock, on the actual visits of
all destination domains. The smaller test exploits the earliest
admissible time on each completed issue. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open _root_.W2.Stream (Issue Posting)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {t : Issue v → Nat} {p : Posting v}

structure GateOrder (v : Pair.Trace B) (n : Nat) (t : Issue v → Nat) : Prop where
  finish : ∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n), a.clock.finish = b.clock.finish
  landLand : ∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n),
    a.clock.land < b.clock.land → a.clock.pack ≤ b.clock.pack
  copyLand : ∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n),
    a.clock.copy < b.clock.land → a.clock.copy ≤ b.clock.pack
  putLand : ∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n),
    a.clock.copy < b.clock.land → t a.issue ≤ b.clock.pack
  putCopy : ∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n),
    a.clock.copy < b.clock.copy → t a.issue ≤ b.clock.copy
  putPut : ∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n),
    a.clock.copy < b.clock.copy → t a.issue ≤ t b.issue

structure GateTest (v : Pair.Trace B) (n : Nat) (t : Issue v → Nat) : Prop where
  finish : ∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n), a.clock.finish = b.clock.finish
  landLand : ∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n),
    a.clock.land < b.clock.land → a.clock.pack ≤ b.clock.pack
  putLand : ∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n),
    a.clock.copy < b.clock.land → t a.issue ≤ b.clock.pack
  putCopy : ∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n),
    a.clock.copy < b.clock.copy → t a.issue ≤ b.clock.copy

theorem Visit.copyLower {d : D} (a : Visit v d n) (legal : ByRead p t) :
    a.clock.copy ≤ t a.issue := by
  rw [← a.started]
  exact legal.lower a.issue (p.done a.endAt).property

theorem gateTest_iff (legal : ByRead p t) : GateOrder v n t ↔ GateTest v n t := by
  refine ⟨fun x => ⟨x.finish,x.landLand,x.putLand,x.putCopy⟩,?_⟩
  intro x
  refine ⟨x.finish,x.landLand,?_,x.putLand,x.putCopy,?_⟩
  · intro d d' a b edge
    exact Nat.le_trans (a.copyLower legal) (x.putLand a b edge)
  intro d d' a b edge
  exact Nat.le_trans (x.putCopy a b edge) (b.copyLower legal)

#assert_proof_axioms Visit.copyLower
#assert_proof_axioms gateTest_iff
#print axioms gateTest_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
