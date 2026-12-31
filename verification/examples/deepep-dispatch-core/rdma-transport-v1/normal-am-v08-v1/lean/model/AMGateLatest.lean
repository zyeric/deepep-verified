import AMGateRange

/-! The product upper endpoint is jointly attained. It is computed
propositionally as the earliest of the three control bounds, including
ties. This is an existence theorem and does not decide an arbitrary
trace or assume an enumerator for its possible visits. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open _root_.W2.Stream (Posting Issue Ended)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {p : Posting v}
    {t top : Issue v → Nat}
local notation "model0" => W2.Rise.model u fit h done

def FirstCeiling (v : Pair.Trace B) (n : Nat) (i : Issue v) (r : Nat) :=
  Ceiling v n i r ∧ ∀ m, Ceiling v n i m → r ≤ m

theorem firstBelow (i : Issue v) :
    ∀ m, Ceiling v n i m → ∃ r, FirstCeiling v n i r := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro cap
    by_cases earlier : ∃ r, r < m ∧ Ceiling v n i r
    · obtain ⟨r,lt,rc⟩ := earlier
      exact ih r lt rc
    exact ⟨m,cap,fun r rc => Nat.le_of_not_lt (fun lt => earlier ⟨r,lt,rc⟩)⟩

theorem ceilings (cold : v.state 0 = Pair.initial B) (complete : v.Finished n) :
    ∃ top : Issue v → Nat, ∀ i, FirstCeiling v n i (top i) := by
  have all (i : Issue v) : ∃ r, FirstCeiling v n i r := by
    obtain ⟨a,eq⟩ := visit cold complete i
    exact firstBelow i _ (.finish a.endAt eq)
  exact ⟨fun i => (all i).choose,fun i => (all i).choose_spec⟩

theorem firstInterval {i : Issue v} {r : Nat} (first : FirstCeiling v n i r) (m : Nat) :
    GateAt v n i m ↔ i.start ≤ m ∧ m ≤ r :=
  ⟨fun ok => ⟨ok.1,ok.2 _ first.1⟩,fun ok =>
    ⟨ok.1,fun _ limit => Nat.le_trans ok.2 (first.2 _ limit)⟩⟩

variable (cold : v.state 0 = Pair.initial B) (complete : v.Finished n)
    (init : GateTest v n Issue.start) (first : ∀ i, FirstCeiling v n i (top i))

include init first in
theorem inBox :
    DeviceClocks v n t ↔ ∀ i, i.start ≤ t i ∧ t i ≤ top i :=
  ⟨fun yes i => (firstInterval (first i) _).mp (yes.2 i),
    fun yes => ⟨init,fun i => (firstInterval (first i) _).mpr (yes i)⟩⟩

include cold complete init first in
theorem room (i : Issue v) : i.start + 1 ≤ top i :=
  (limitsOfLegal cold complete (plusDelay (Posting.now v)).byRead (plusOfInitial init) i).2 _
    (first i).1

include cold complete init first in
theorem atTop : DeviceClocks v n top :=
  (inBox init first).mpr (fun i => ⟨Nat.le_of_lt (room cold complete init first i),Nat.le_refl _⟩)

include cold complete init first in
theorem attainedLimits (p : Posting v) :
    ClockLimits p (DeviceClocks v n) (fun e => top e.issue) := by
  have lt := room cold complete init first
  refine ⟨(inBox init first).mpr (fun i => ⟨Nat.le_refl _,Nat.le_of_lt (lt i)⟩),
    fun _ mem x => ((inBox init first).mp mem x.val).1,
    fun _ mem e => ((inBox init first).mp mem e.issue).2,?_,?_⟩
  · intro e
    apply (inBox init first).mpr
    intro i
    by_cases same : i = e.issue
    · subst i
      rw [singleHere]
      exact ⟨Nat.le_of_lt (lt _),Nat.le_refl _⟩
    rw [singleAway _ _ _ same]
    exact ⟨Nat.le_refl _,Nat.le_of_lt (lt _)⟩
  intro x none
  obtain ⟨a,eq⟩ := visit cold complete x.val
  exact (none a.endAt eq).elim

theorem latestAgreement (main : Endpoint model0) (initial : GateTest v n Issue.start) :
    ∃ last : Issue v → Nat, (∀ i, FirstCeiling v n i (last i)) ∧
      (∀ i, i.start < last i) ∧ DeviceClocks v n last ∧
      ∀ p : Posting v,
        ClockLimits p (DeviceClocks v n) (fun e => last e.issue) ∧
        ∀ C : (Issue v → Nat) → Prop,
          Joint model0 p C (exactDevice model0 p) ↔
            ∀ t, C t → ∀ i, i.start ≤ t i ∧ t i ≤ last i := by
  obtain ⟨last,law⟩ := ceilings h.cold done
  refine ⟨last,law,room h.cold done initial law,atTop h.cold done initial law,?_⟩
  intro q
  refine ⟨attainedLimits h.cold done initial law q,?_⟩
  intro C
  rw [allDeviceClocks main q]
  exact ⟨fun ok t' hit => (inBox initial law).mp (ok t' hit),
    fun ok t' hit => (inBox initial law).mpr (ok t' hit)⟩

#assert_proof_axioms firstBelow
#assert_proof_axioms ceilings
#assert_proof_axioms firstInterval
#assert_proof_axioms inBox
#assert_proof_axioms room
#assert_proof_axioms atTop
#assert_proof_axioms attainedLimits
#assert_proof_axioms latestAgreement
#print axioms latestAgreement
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
