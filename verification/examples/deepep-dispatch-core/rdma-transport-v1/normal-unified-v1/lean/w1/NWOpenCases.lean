import NWOpen
import LWIndependent
import VEarliest

/-! All witnesses use the seven-token launch. At the very same pending
cut a fresh state-changing step fails the strict guard while a different
state-changing step on the same channel permits effective progress. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.Examples
open Q1.Progress.Evening (Provider)
open Independent (B split divergent starved stale hole)
open Viability (phase)
set_option maxRecDepth 65536
set_option maxHeartbeats 9500000

/-- Before eight retirement attempts there are no scanner actions on
the chosen channel. Each subsequent visit advances at most one phase. -/
theorem lag (d : D) (i : Nat) :
    phase (((split.channel 0).state i).scan d) ≤ i - 8 := by
  induction i with
  | zero => exact Nat.le_refl 0
  | succ i prior =>
    by_cases hit : (split.channel 0).site i = .scan d
    · have late : 8 ≤ i := by
        apply Nat.le_of_not_gt
        intro early
        have h : split.offer i = ⟨0,divergent i⟩ :=
          Independent.head divergent (by omega : i < 23)
        change ((split.offer i).atChannel 0).site = .scan d at hit
        simp [h,Choice.atChannel,Independent.divergent,early,fresh] at hit
      rw [Viability.scanAt hit]
      exact Nat.le_trans (Viability.phaseUpper _ _ _) (by omega)
    rw [Viability.scanStable hit]
    omega

theorem strict22 : Provider split 22 := by
  apply (prefixLegal_iff (v := split) rfl 22).mp
  rintro i lt (⟨c,w,l,x,j,jumped⟩ | ⟨c,d,vote⟩)
  · exact Independent.backed i c w l x j jumped
  have h : split.offer i = ⟨0,divergent i⟩ :=
    Independent.head divergent (by omega : i < 23)
  have zero : c = 0 := vote.1.symm.trans (congrArg Choice.channel h)
  subst c
  have last : phase (((split.channel 0).state i).scan d) = 14 := vote.2.2.1
  have prior := lag d i
  omega

theorem badFresh :
    split.offer 22 = ⟨0,fresh (.scan 1)⟩ ∧
    Move split split 22 0 ∧ ¬ Provider split 23 ∧ Unfinished split 22 0 := by
  have choice : split.offer 22 = ⟨0,fresh (.scan 1)⟩ :=
    Independent.head divergent (by decide : 22 < 23)
  have vote := Independent.divided
  have diff : split.state 23 0 ≠ split.state 22 0 := by
    intro same
    have old : phase ((split.state 22 0).scan 1) = 14 := vote.2.2.1
    have after : phase ((split.state 23 0).scan 1) = 15 := vote.2.2.2.1
    rw [same,old] at after
    contradiction
  refine ⟨choice,moved ⟨rfl,fun _ _ => rfl⟩ vote.1 diff,?_,?_⟩
  · exact fun ok => (prefixLegal_iff (v := split) rfl 23).mpr ok 22
      (Nat.lt_succ_self _) (.inr ⟨0,1,vote⟩)
  intro done
  exact diff ((split.channel 0).stays (i := 22) done 23 (Nat.le_succ _))

/-- Distinct strict move, same channel and initial 22 choices. In
particular the proof of escape cannot choose the observed fresh scan. -/
theorem fork :
    ∃ w m i, Move split w 22 0 ∧ w.offer 22 ≠ split.offer 22 ∧
      ProgressTo w m ∧ FirstChange (w.channel 0).cut 22 i ∧ i < m ∧
      Native.Joint.Advance w 0 i := by
  obtain ⟨w,m,i,step,progress,first,lt,advance⟩ :=
    escape strict22 badFresh.2.2.2
  refine ⟨w,m,i,step,?_,progress,first,lt,advance⟩
  intro same
  apply badFresh.2.2.1
  apply Timeout.preserve (progress.readings 23)
  refine ⟨step.1.1.symm,?_⟩
  intro j before
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ before) with rfl | earlier
  · exact same
  exact (step.1.2 j earlier).symm

def Excluded (v : Pair.Trace B) (k : Nat) :=
  ∀ w, Viability.PairedSame v w k → ¬ ∃ m, w.Finished m ∧ Provider w m

/-- Logical prefix records survive on both sides of the guard. The
two exclusions are universal over continuations, including those that
might try to stop at an earlier cut. -/
theorem rejected :
    B.length 0 = 7 ∧ OpenRun Independent.payload split rfl ∧ OpenRun Independent.payload hole rfl ∧
    Provider split 22 ∧ Escape split 22 0 ∧
    Excluded split 23 ∧ Excluded hole 19 ∧
    (∃ m, split.Finished m) ∧ (∃ k, hole.Finished k) := by
  have fairSplit : split.Fair := Native.extendFair _ _
  have fairHole : hole.Fair := Native.extendFair _ _
  exact ⟨Independent.shape.1,openRun Independent.payload rfl,openRun Independent.payload rfl,
    strict22,escape strict22 badFresh.2.2.2,
    fun _ same => noRetained (v := split) (i := 22) rfl (.inr ⟨0,1,Independent.divided⟩) same,
    fun _ same => noRetained (v := hole) (i := 18) rfl (.inl ⟨_,_,_,_,_,Independent.jumped⟩) same,
    split.actualFinish rfl fairSplit,hole.actualFinish rfl fairHole⟩

/-- Every finite prefix of the legal but starved run admits immediate
strict progress on channel one. The actual run never takes it. In the
other direction a serviced trace can still fail eventual visibility. -/
theorem forever :
    OpenRun Independent.payload starved rfl ∧ OpenRun Independent.payload stale Independent.blocked.start ∧
    (∀ n, Provider starved n ∧ Unfinished starved n 1 ∧ Escape starved n 1 ∧
      starved.state (n+1) 1 = starved.state n 1) ∧
    (∀ n, Provider stale n) ∧
    (SettledSamples starved ∧ ¬ RetryService starved ∧ ¬ ∃ m, ProgressTo starved m) ∧
    (RetryService stale ∧ ¬ SettledSamples stale ∧ ¬ ∃ m, ProgressTo stale m) := by
  have legal := (prefixes_iff (v := starved) rfl).mp (Overlooked.always B)
  refine ⟨openRun Independent.payload rfl,openRun Independent.payload Independent.blocked.start,?_,
    (prefixes_iff Independent.blocked.start).mp Independent.legalStale,
    ⟨Overlooked.settled B,Independent.missesService,fun ⟨_,p⟩ => Independent.missesService p.service⟩,
    ⟨Independent.stillServed,Independent.missesVisibility,
      fun ⟨_,p⟩ => Independent.missesVisibility p.settling⟩⟩
  intro n
  exact ⟨legal n,Overlooked.busy B n,escape (legal n) (Overlooked.busy B n),
    (Overlooked.right B (n+1)).trans (Overlooked.right B n).symm⟩

#assert_proof_axioms lag
#assert_proof_axioms strict22
#assert_proof_axioms badFresh
#assert_proof_axioms fork
#assert_proof_axioms rejected
#assert_proof_axioms forever
#print axioms fork
#print axioms rejected
#print axioms forever
end Q1.Progress.Output.Dispatch.Late.Night.Examples
