import NWRun
import LWDetected

/-! Acceptance does not require allocating a device model. The finite
test and actual completion imply global legality on this same tape. -/
namespace Q1.Progress.Output.Dispatch.Late.Night
open Q1.Progress.Evening (Provider)
open CommVerify.EventGraph (Consistent Execution)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Posting Event)
set_option maxRecDepth 65536
set_option maxHeartbeats 10500000
variable {B : Launch} {v : Pair.Trace B} (cold : v.state 0 = Pair.initial B)

include cold
theorem decision (fuel m : Nat) :
    Online.packed v fuel = (m,.accepted) ↔ m ≤ fuel ∧ First v m ∧ Provider v m := by
  have test : Online.Stopped v 0 fuel (Online.packed v fuel) := by
    rw [Online.packed_eq]
    exact Online.position v fuel
  constructor
  · intro eq
    rw [eq] at test
    obtain ⟨ready,done⟩ := (Timeout.accept cold m).mp test.atStop
    refine ⟨by simpa using test.bound.2,⟨done,?_⟩,ready⟩
    intro j fin
    exact Nat.le_of_not_lt fun lt =>
      ((Timeout.pending cold j).mp (test.earlier j (Nat.zero_le _) lt)).2 fin
  rintro ⟨le,first,ready⟩
  have legal := ((terminal_iff cold).mpr ⟨m,first.1,ready⟩).2
  have supplies := (prefixes_iff cold).mp legal
  generalize eq : Online.packed v fuel = ans at test ⊢
  have win := (Timeout.accept cold m).mpr ⟨ready,first.1⟩
  have lo : m ≤ ans.1 := by
    apply Nat.le_of_not_lt
    intro early
    have wait := (Timeout.pending cold ans.1).mpr
      ⟨supplies _,fun fin => Nat.not_le_of_lt early (first.2 _ fin)⟩
    have lim := test.limit (test.atStop.symm.trans wait)
    omega
  have hi : ans.1 ≤ m := by
    apply Nat.le_of_not_lt
    intro late
    have contra := test.earlier m (Nat.zero_le _) late
    rw [win] at contra
    contradiction
  have same := Nat.le_antisymm hi lo
  exact Prod.ext same (test.atStop.symm.trans ((congrArg (Timeout.status v) same).trans win))

theorem eventual :
    (∃ m, Online.packed v m = (m,.accepted)) ↔ RetryService v ∧ SettledSamples v ∧ ReadsLegal v := by
  rw [← and_assoc,← rawFair_iff]
  constructor
  · rintro ⟨m,hit⟩
    obtain ⟨_,first,ready⟩ := (decision cold m m).mp hit
    exact (terminal_iff cold).mpr ⟨m,first.1,ready⟩
  rintro ⟨fair,legal⟩
  obtain ⟨_,done⟩ := v.actualFinish cold fair
  obtain ⟨m,first⟩ := earliest done
  exact ⟨m,(decision cold m m).mpr ⟨Nat.le_refl _,first,(prefixes_iff cold).mp legal m⟩⟩

theorem successful (u : DLayout.SharedInput B) {p : Posting v} {X : Execution (Event p) Nat}
    (ok : Consistent (program (_root_.W2.Stream.trace u.bytes cold p)) X)
    {fuel m : Nat} (win : Online.packed v fuel = (m,.accepted)) :
    Run u cold X ∧ ProgressTo v m ∧
      ∀ k, m ≤ k → Cell X k = specification u ∧ Online.packed v k = (m,.accepted) := by
  obtain ⟨_,first,ready⟩ := (decision cold fuel m).mp win
  obtain ⟨fair,legal⟩ := (terminal_iff cold).mpr ⟨m,first.1,ready⟩
  have good := proveRun u cold ok
  exact ⟨good,progressTo cold fair legal first,fun k le =>
    ⟨((good.outputs k).2.2.2 ((first.iff cold k).mp le)).1,
      (decision cold k m).mpr ⟨le,first,ready⟩⟩⟩

#assert_proof_axioms decision
#assert_proof_axioms eventual
#assert_proof_axioms successful
#print axioms successful
end Q1.Progress.Output.Dispatch.Late.Night
