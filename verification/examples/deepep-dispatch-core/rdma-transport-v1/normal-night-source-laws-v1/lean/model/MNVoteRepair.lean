import MNVoteExact
import MNVoteSplit
import NWOpen

/-! A repairable prefix, with actual offers. The first 22 choices
include seven retirement probes and their visits. The bad terminal
probe is excluded. A single admissible continuation of that very
prefix suffices to separate owner agreement from the exact vote law. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Ballot
open N9.CoordinatorWindow.Projected (activeLane)
open Viability (Aligned blank phase)
open CreditBridge (board)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {B : Launch} {v : Pair.Trace B} {a : Input} {u : Run a}
  {r : R} {d : D} {l : L} {n i : Nat}
open Independent (split divergent)

theorem phaseLimit (b : Scanner) (p : Ports) (o : ScanRead) :
    phase (b.tick p o) ≤ phase b + 1 := by
  cases live : b.exited with
  | true => simp [Scanner.tick,live]
  | false =>
    by_cases room : b.cursor < 8
    · exact Nat.le_of_eq (Viability.phase_next live room p o).1
    cases h : b.empty <;> simp [Scanner.tick,Scanner.finish,live,room,h,phase]

theorem slowStart (cold : u.state 0 = World.initial a) (k : Nat)
    (quiet : ∀ j, j < k → u.site j ≠ .scan d) (i : Nat) :
    phase (board u d i) ≤ i - k := by
  induction i with
  | zero =>
    have at0 : phase (board u d 0) = 0 := by unfold board; rw [cold]; rfl
    rw [at0]
    exact Nat.zero_le _
  | succ j ih =>
    by_cases hit : u.site j = .scan d
    · have later : k ≤ j := Nat.le_of_not_gt fun h => quiet j h hit
      unfold board at ih ⊢
      rw [Extra.scanStep d j hit]
      exact Nat.le_trans (phaseLimit _ _ _) (by omega)
    unfold board at ih ⊢
    rw [Extra.scanFrame d j hit]
    exact Nat.le_trans ih (by omega)

theorem firstRowsQuiet (c d : D) (j : Nat) (lt : j < 8) :
    (split.channel c).site j ≠ .scan d := by
  intro scan
  have selected : (split.offer j).channel = c :=
    chooseBusy (v := split) (c := c) (by rw [scan]; intro h; contradiction)
  rw [Run.site,chosenOffer selected] at scan
  have atJ : split.offer j = ⟨0,divergent j⟩ :=
    Independent.head divergent (by omega : j < 23)
  simp [atJ,Independent.divergent,lt,fresh] at scan

theorem safeUntilLast : Q1.Progress.Evening.Provider split 22 := by
  have cold : split.state 0 = Pair.initial Independent.B := rfl
  apply (prefixLegal_iff cold 22).mp
  rintro i lt (⟨c,w,l,x,j,bad⟩ | ⟨c,d,vote⟩)
  · exact Independent.backed i c w l x j bad
  have p := (lastVote_iff.mp vote).2.1
  have lim := slowStart (Native.coldChannel split cold c) 8 (firstRowsQuiet c d) i
  rw [p] at lim
  omega

theorem earlierMismatch {w : Pair.Trace Independent.B} (same : Viability.PairedSame split w 22) :
    ¬ ScanOwnerAgreement w := by
  have eq := same.channel 0
  have early : 8 < 22 := by decide
  have probe : RetirementProbe (w.channel 0) 1 8 0 := by
    unfold RetirementProbe
    rw [← eq.site early,← eq.state (Nat.le_of_lt early)]
    exact splitFirstProbe
  intro ok
  have ok8 := ok 0 1 8 0 probe
  rw [← eq.state (Nat.le_of_lt early),← eq.values early] at ok8
  exact splitFirstMismatch ok8

theorem repaired :
    ∃ w m, Viability.PairedSame split w 22 ∧ ProgressTo w m ∧
      (∀ n, Covered w n) ∧ ¬ ScanOwnerAgreement w ∧ ¬ ScanVoteEpoch w := by
  obtain ⟨w,m,same,done⟩ := progressExtension safeUntilLast
  have cold := (done.readings 0).cold
  have good := (prefixes_iff cold).mpr done.readings
  have all := (p8_iff_covered cold).mp (fun i c d h => good i (.inr ⟨c,d,h⟩))
  have no := earlierMismatch same
  exact ⟨w,m,same,done,all,no,fun epoch =>
    no (ownerAgreementOfCoherence (coherenceOfEpoch epoch))⟩

theorem firstFailure :
    (Q1.Progress.Evening.Monitor.AllWords.atTime split 23).strict = some 22 := by
  have cold : split.state 0 = Pair.initial Independent.B := rfl
  exact (alarm_iff cold 23 22).mpr
    ⟨Nat.lt_succ_self _,safeUntilLast,.inr ⟨0,1,Independent.divided⟩⟩

#assert_proof_axioms phaseLimit
#assert_proof_axioms slowStart
#assert_proof_axioms firstRowsQuiet
#assert_proof_axioms safeUntilLast
#assert_proof_axioms earlierMismatch
#assert_proof_axioms repaired
#assert_proof_axioms firstFailure
#print axioms repaired

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Ballot
