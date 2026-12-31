import EVPulse
import LWScheduler
import ProgressHistory

/-! Same-trace word history before any whole-prefix admissibility test.
A post-cut index belongs to the Q1 versioned-word alphabet. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open CommVerify.DeepEP.Normal
open Q1.Progress.Evening (AtRead Birth Origin Backed)
open Q1.Progress.Evening.Interval (clip floorAt)

set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

variable {a : Input} {B : Launch} {v : Pair.Trace B}
  {i j n x : Nat} {c d : D} {w : Word} {l : L}

def SeenValue (u : Run a) (i : Nat) (w : Word) (x : Nat) : Prop :=
  ∃ j, j ≤ i ∧ w.value (u.cut j) = x

theorem SeenValue.extend {u : Run a} {k : Nat}
    (seen : SeenValue u i w x) (le : i ≤ k) : SeenValue u k w x := by
  obtain ⟨j,hj,eq⟩ := seen
  exact ⟨j,Nat.le_trans hj le,eq⟩

theorem seenInitial {u : Run a} (cold : u.state 0 = World.initial a) :
    SeenValue u i w 0 :=
  ⟨0,Nat.zero_le _,by rw [Run.cut,cold]; exact Q1.Progress.Evening.Interval.zero a w⟩

theorem seenLatest {u : Run a} : SeenValue u i w (w.value (u.cut i)) :=
  ⟨i,Nat.le_refl _,rfl⟩

/-- The key is fixed to the effective reader's channel and word.
The source's post-cut is at or before the reader's pre-cut. -/
def WordSource (v : Pair.Trace B) (i : Nat) (c : D) (w : Word) (x : Nat) : Prop :=
  ∃ j, Pulse.Writes v i (.put c w j) ∧ Pulse.number v (.put c w j) = x

theorem wordSource_iff_seen :
    WordSource v i c w x ↔ SeenValue (v.channel c) i w x := by
  constructor
  · rintro ⟨j,write,eq⟩
    exact ⟨j,write.1,eq⟩
  · rintro ⟨j,le,eq⟩
    induction j with
    | zero =>
      exact ⟨0,⟨le,fun t lt => (Nat.not_lt_zero t lt).elim⟩,eq⟩
    | succ k ih =>
      by_cases flat : w.value ((v.channel c).cut k) = x
      · exact ih (Nat.le_trans (Nat.le_succ _) le) flat
      · have hi := Q1.Progress.Evening.monotone (v.channel c) w (Nat.le_succ k)
        rw [eq] at hi
        have rise := Nat.lt_of_le_of_ne hi flat
        refine ⟨k+1,Pulse.signal_iff.mpr ⟨le,?_⟩,eq⟩
        exact Nat.lt_of_lt_of_eq rise eq.symm

theorem wordSource_unique {k : Nat}
    (left : Pulse.Writes v i (.put c w j))
    (right : Pulse.Writes v i (.put c w k))
    (same : Pulse.number v (.put c w j) = Pulse.number v (.put c w k)) : j = k := by
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · exact (Nat.ne_of_lt (right.2 j lt) same).elim
  · exact eq
  · exact (Nat.ne_of_lt (left.2 k gt) same.symm).elim

theorem effectiveSource_iff_birth :
    WordSource v i c w ((v.channel c).values i w l) ↔
      ∃ j, Birth (v.channel c) i w l j := by
  constructor
  · intro source
    have origin : Origin (v.channel c) i w l := wordSource_iff_seen.mp source
    exact origin.birth
  · rintro ⟨j,birth⟩
    exact wordSource_iff_seen.mpr ⟨j,birth.earlier,birth.value⟩

theorem effectiveSource_iff_lookup :
    WordSource v i c w ((v.channel c).values i w l) ↔
      ∃ j, Pulse.source v (.get c w i l) = .put c w j := by
  rw [effectiveSource_iff_birth]
  exact ⟨fun ⟨j,birth⟩ => ⟨j,Pulse.source_iff.mpr birth⟩,
    fun ⟨j,lookup⟩ => ⟨j,Pulse.source_iff.mp lookup⟩⟩

theorem effectiveSource_iff_noJump (cold : v.state 0 = Pair.initial B)
    (ask : AtRead (v.channel c) i w l) :
    WordSource v i c w ((v.channel c).values i w l) ↔
      ∀ x j, ¬ Jumped v i c w l x j := by
  have sample := Q1.Progress.Evening.Interval.absent_iff (Native.coldChannel v cold c) i w l
  constructor
  · intro source x j jump
    exact sample.mpr ⟨j,jump.skipped⟩ (wordSource_iff_seen.mp source)
  · intro safe
    apply wordSource_iff_seen.mpr
    apply Classical.byContradiction
    intro absent
    obtain ⟨j,skipped⟩ := sample.mp absent
    obtain ⟨x,jump⟩ := jumped_at (v := v) (c := c) ask skipped
    exact safe x j jump

theorem prefixNoJump_iff_wordSources (cold : v.state 0 = Pair.initial B) :
    (∀ i, i < n → ∀ c w l x j, ¬ Jumped v i c w l x j) ↔
      ∀ i, i < n → ∀ c w l, AtRead (v.channel c) i w l →
        WordSource v i c w ((v.channel c).values i w l) := by
  constructor
  · exact fun h i hi c w l ask => (effectiveSource_iff_noJump cold ask).mpr (h i hi c w l)
  · exact fun h i hi c w l x j jump =>
      (effectiveSource_iff_noJump cold jump.1.ask).mp (h i hi c w l jump.1.ask) x j jump

theorem defaultSource (noneSample : ((v.channel c).offer i).sample l = none) :
    WordSource v i c w ((v.channel c).values i w l) := by
  have value : (v.channel c).values i w l = w.value ((v.channel c).cut i) :=
    World.latestLane _ _ _ w l noneSample
  rw [value]
  exact wordSource_iff_seen.mpr seenLatest

/-- A native report put occurs exactly on the post-cut of its recorded
batchStore, and the stored cumulative count is its value. -/
theorem reportWrite_iff (cold : v.state 0 = Pair.initial B) (r : R) (s : S) :
    (Pulse.Writes v i (.put c (.report d r s) (j+1)) ∧
      Pulse.number v (.put c (.report d r s) (j+1)) = x) ↔
      j < i ∧ (v.channel c).Stores d r s j x := by
  constructor
  · rintro ⟨put,number⟩
    obtain ⟨prior,rise⟩ := Pulse.signal_iff.mp put
    have pos : (((v.channel c).cut (j+1)).port d r).report s ≠ 0 := by
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) rise)
    obtain ⟨k,le,store⟩ := (v.channel c).written (Native.coldChannel v cold c) d r (j+1) s pos
    have value := ((v.channel c).storeProperties s _ store).2.2.1
    have same : k = j := by
      apply Nat.le_antisymm (Nat.le_of_lt_succ le)
      apply Nat.le_of_not_gt
      intro before
      have mono := Q1.Progress.Evening.monotone (v.channel c) (.report d r s)
        (Nat.succ_le_of_lt before)
      change (((v.channel c).cut (k+1)).port d r).report s ≤
        (((v.channel c).cut j).port d r).report s at mono
      rw [value] at mono
      exact Nat.not_lt_of_ge mono rise
    subst k
    change (((v.channel c).cut (j+1)).port d r).report s = x at number
    exact ⟨prior,number ▸ store⟩
  · rintro ⟨prior,store⟩
    obtain ⟨rise,_,value,_⟩ := (v.channel c).storeProperties s x store
    exact ⟨Pulse.signal_iff.mpr ⟨prior,Nat.lt_of_lt_of_eq rise value.symm⟩,value⟩

theorem reportSource_iff (cold : v.state 0 = Pair.initial B) (r : R) (s : S) :
    WordSource v i c (.report d r s) x ↔
      x = 0 ∨ ∃ j, j < i ∧ (v.channel c).Stores d r s j x := by
  constructor
  · rintro ⟨j,put,number⟩
    cases j with
    | zero =>
      left
      change (Word.report d r s).value ((v.channel c).cut 0) = x at number
      rw [Run.cut,Native.coldChannel v cold c,
        Q1.Progress.Evening.Interval.zero] at number
      exact number.symm
    | succ j => exact .inr ⟨j,(reportWrite_iff cold r s).mp ⟨put,number⟩⟩
  · rintro (rfl | ⟨j,prior,store⟩)
    · exact wordSource_iff_seen.mpr (seenInitial (Native.coldChannel v cold c))
    · exact ⟨j+1,(reportWrite_iff cold r s).mpr ⟨prior,store⟩⟩

#assert_proof_axioms wordSource_iff_seen
#assert_proof_axioms wordSource_unique
#assert_proof_axioms effectiveSource_iff_lookup
#assert_proof_axioms prefixNoJump_iff_wordSources
#assert_proof_axioms defaultSource
#assert_proof_axioms reportWrite_iff
#assert_proof_axioms reportSource_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
