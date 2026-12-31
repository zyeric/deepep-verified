import MNVote
import LWScenario

/-! Locate the earlier retirement observation that poisons an archived
reachable execution. The last probe uses a fresh raw offer. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight

open N9.CoordinatorWindow.Projected (activeLane)
open CreditBridge.Lift (Same)
open Independent (B split divergent)
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000

private def localSplit : Run (B.slice 0) := driveRun .initial divergent

private theorem selectedPrefix : Same localSplit (split.channel 0) 23 :=
  Independent.observe divergent 23

theorem splitFirstProbe : RetirementProbe (split.channel 0) 1 8 0 := by
  have early : (8 : Nat) < 23 := by decide
  unfold RetirementProbe
  rw [← selectedPrefix.site early,← selectedPrefix.state (Nat.le_of_lt early)]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem splitFirstReads :
    (((split.channel 0).state 8).scan 1).sample (activeLane 0) = none ∧
    (((split.channel 0).state 8).ports 1 0).retired = true ∧
    (split.channel 0).values 8 (.retired 1 0) (activeLane 0) = 1 ∧
    (split.channel 0).values 8 (.retired 1 0) 30 = 0 := by
  have early : (8 : Nat) < 23 := by decide
  rw [← selectedPrefix.state (Nat.le_of_lt early),← selectedPrefix.values early]
  refine ⟨rfl,?_⟩
  decide +kernel

theorem splitFirstMismatch :
    ¬ ProbeOwnerAgreement (((split.channel 0).state 8).scan 1)
      (((split.channel 0).state 8).ports 1) (scanRead ((split.channel 0).values 8) 1) 0 := by
  obtain ⟨empty,retired,owner,other⟩ := splitFirstReads
  intro ok
  have owns : (scanRead ((split.channel 0).values 8) 1).flag (activeLane 0) 0 = true := by
    simp [scanRead,owner]
  have wrong := ok 0 empty retired owns 30
  simp [scanRead,other] at wrong

theorem splitNoEpoch : ¬ ScanVoteEpoch split := by
  intro epoch
  exact splitFirstMismatch
    (ownerAgreementOfCoherence (coherenceOfEpoch epoch) 0 1 8 0 splitFirstProbe)

theorem splitFinalFresh : split.offer 22 = ⟨0,fresh (.scan 1)⟩ :=
  Independent.head divergent (by decide : 22 < 23)

theorem splitCallsOutEarlierProbe :
    (∀ i c w l x j, ¬ Jumped split i c w l x j) ∧
    ¬ ScanVoteEpoch split ∧ split.offer 22 = ⟨0,fresh (.scan 1)⟩ ∧
    LastVote split 22 0 1 :=
  ⟨Independent.backed,splitNoEpoch,splitFinalFresh,Independent.divided⟩

#assert_proof_axioms splitFirstProbe
#assert_proof_axioms splitFirstReads
#assert_proof_axioms splitFirstMismatch
#assert_proof_axioms splitNoEpoch
#assert_proof_axioms splitFinalFresh
#assert_proof_axioms splitCallsOutEarlierProbe

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
