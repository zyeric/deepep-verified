import BBreakpoint
import BEmbed

/-! Lift the supplied split-vote example into a genuinely retained Pair tape.
This example separates three claims: full finite-prefix replay, a costed
continuation with all numerical endpoints backed, and an exact fair continuation. -/
namespace Q1.Progress.Native.Joint.Mapping.Fork
open CreditBridge
open N9.CoordinatorWindow.Projected (activeLane)
open Lift.SplitVote (run input choose)

abbrev exampleRun := focus Cases.vacant 0 run
abbrev saved := tape exampleRun.offer 24
abbrev here := exampleRun.state 24

theorem onLeft : exampleRun.channel 0 = run := selected run rfl
theorem plays : Global Cases.vacant saved here := allChannels exampleRun rfl 24
theorem realizes : Realizes exampleRun saved := (atPrefix exampleRun rfl 24).2

theorem second : Lift.Reads run 1 24 := by
  intro i _
  have now (s : S) (w : Word) : run.values i w (activeLane s) = w.value (run.cut i) := by
    apply World.latestLane
    change (choose i).sample (activeLane s) = none
    have ne : activeLane s ≠ 30 := by rcases two s with rfl|rfl <;> decide
    unfold choose
    split
    · rfl
    · simp [ne]
  constructor
  · intro s _ _
    exact ⟨i,Nat.le_refl i,(now 1 (.credit 1 s)).symm⟩
  · intro s r _
    refine ⟨i,Nat.le_refl i,?_⟩
    rw [raw,now]
    exact (Nat.min_self _).symm
  · intro site
    change (choose i).site = .scan 1 at site
    unfold choose at site
    split at site <;> simp [fresh] at site

theorem fits : Reads exampleRun 24 := by
  intro c d
  rcases two c with rfl|rfl
  · rw [onLeft]
    rcases two d with rfl|rfl
    · exact Lift.SplitVote.fits
    · exact second
  · apply Lift.latest _ d (coldChannel exampleRun rfl 1)
    intro i _
    change (exampleRun.state i 1).values _ ((Choice.mk 0 (run.offer i)).atChannel 1) = _
    rw [show (Choice.mk 0 (run.offer i)).atChannel 1 = fresh .idle from rfl]
    exact World.latestValues _ _ _

theorem retained : Fits Cases.vacant saved := by
  apply (fitIff realizes).mpr
  unfold saved
  rw [tape_length]
  exact fits

theorem eachFair {w : Pair.Trace Cases.vacant} (kept : Realizes w saved) (fair : w.Fair) :
    Exact w 24 ∧ ∃ i, 24 ≤ i ∧ Lift.Breaks (w.channel 0) 0 i ∧ ¬Exact w (i+1) := by
  have h := same (realizes.coincide kept 0)
  have old := retained w kept
  unfold saved at h old
  rw [tape_length] at h old
  rw [onLeft] at h
  obtain ⟨i,le,b⟩ := Lift.SplitVote.noFairExact _ h (fair 0)
  exact ⟨old,i,le,b,fun ok => Nat.not_succ_le_self i ((b.sharp 0 _).mp (ok 0 0))⟩

theorem blocked : ¬ CanFinish Cases.vacant saved here := by
  rintro ⟨w,l,n,h,_⟩
  have e := h.execution
  obtain ⟨i,_,b,_⟩ := (eachFair ⟨e.properties.cold,e.same⟩ e.fair).2
  exact b.misses (l.accepted 0 0 i)

theorem separation :
    PrefixResult Cases.vacant saved here ∧ Fits Cases.vacant saved ∧
      Endpoint.Extendible Cases.vacant saved here ∧
      ¬ReadyToResume here ∧ ¬Restorable Cases.vacant saved here ∧
      ¬CanFinish Cases.vacant saved here :=
  ⟨compose plays,retained,(Endpoint.feasible (x := exampleRun) rfl 24).mpr (backed fits),
    fun ready => blocked (preserveFit plays retained ready),
    fun restore => blocked ((criterion plays).mpr restore),blocked⟩

theorem cliff (k : Nat) : Exact exampleRun k ↔ k ≤ 24 := by
  constructor
  · intro h
    have e := h 0 0
    rw [onLeft] at e
    exact (Lift.SplitVote.impossible.sharp 0 _).mp e
  · exact exactWindow ((exactIff (v := exampleRun) rfl 24).mpr fits)

#assert_proof_axioms onLeft
#assert_proof_axioms plays
#assert_proof_axioms realizes
#assert_proof_axioms second
#assert_proof_axioms fits
#assert_proof_axioms retained
#assert_proof_axioms eachFair
#assert_proof_axioms blocked
#assert_proof_axioms separation
#assert_proof_axioms cliff
end Q1.Progress.Native.Joint.Mapping.Fork
