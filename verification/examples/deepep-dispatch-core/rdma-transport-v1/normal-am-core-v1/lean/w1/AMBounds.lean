import AMCommon
import AMOneClock

/-! Test the union of all strict orders using only issue starts,
completion bounds and event labels. A missing end has no finite upper
bound. Deposits of the same issue always move together. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Issue Posting Ended active deposit)
open scoped Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B}

/-- This statement is false for every n if the sent issue never ends. -/
def EndsBy (p : Posting v) (bound : Ended v → Nat) (x : p.Written) (n : Nat) :=
  ∃ e : Ended v, e.issue = x.val ∧ bound e ≤ n

theorem endsBy_upper (p : Posting v) {C : (Issue v → Nat) → Prop} {bound : Ended v → Nat}
    (limits : ClockLimits p C bound) {x : p.Written} {n : Nat}
    (ends : EndsBy p bound x n) {tick} (mem : C tick) : tick x.val ≤ n := by
  obtain ⟨e,eq,le⟩ := ends
  rw [← eq]
  exact Nat.le_trans (limits.upper tick mem e) le

theorem boundsRead_iff (p : Posting v) {C : (Issue v → Nat) → Prop} {bound : Ended v → Nat}
    (limits : ClockLimits p C bound) :
    (∀ tick, C tick → ByRead p tick) ↔ ∀ e : Ended v, bound e ≤ e.last := by
  constructor
  · intro read e
    have hi := (read _ (limits.attained e)).upper e
    rw [singleHere] at hi
    exact hi
  intro hi tick mem
  exact ⟨fun i sent => limits.lower tick mem ⟨i,sent⟩,
    fun e => Nat.le_trans (limits.upper tick mem e) (hi e)⟩

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {C : (Issue v → Nat) → Prop} {bound : Ended v → Nat}
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "trial" => raw u.bytes cold p
local notation "firstS" => raw u.bytes cold p Issue.start

/-- A strict order can arise already at start or by moving just the
right endpoint, provided the left one is not in the same write group. -/
def MayPrecede (bound : Ended v → Nat) (i j : Event p) :=
  stamp firstS i < stamp firstS j ∨
    ∃ x : p.Written, ∃ f : F, j = deposit p x f ∧
      (¬ ∃ g : F, i = deposit p x g) ∧ ¬ EndsBy p bound x (stamp firstS i)

theorem mayPrecede_iff (limits : ClockLimits p C bound) (i j : Event p) :
    MayPrecede u cold p bound i j ↔
      ∃ tick, C tick ∧ stamp (trial tick) i < stamp (trial tick) j := by
  constructor
  · rintro (start|⟨x,f,rfl,outside,late⟩)
    · exact ⟨Issue.start,limits.initial,start⟩
    have delay (n : Nat) (mem : C (singleTick x.val n)) (lt : stamp firstS i < n) :
        ∃ tick, C tick ∧ stamp (trial tick) i < stamp (trial tick) (deposit p x f) := by
      refine ⟨_,mem,?_⟩
      rw [stampOutside u.bytes cold p x n i outside,depositStamp,singleHere]
      exact lt
    by_cases done : ∃ e : Ended v, e.issue = x.val
    · obtain ⟨e,eq⟩ := done
      have mem := limits.attained e
      rw [eq] at mem
      exact delay (bound e) mem (Nat.lt_of_not_ge (fun le => late ⟨e,eq,le⟩))
    have none : ∀ e : Ended v, e.issue ≠ x.val := fun e eq => done ⟨e,eq⟩
    let n := x.val.start + stamp firstS i + 1
    exact delay n (limits.free x none n (by unfold n; omega)) (by unfold n; omega)
  rintro ⟨tick,mem,lt⟩
  have start := stampStart u.bytes cold p tick (limits.lower tick mem) i
  rcases stampCases u.bytes cold p j with fixed|⟨x,f,rfl⟩
  · rw [fixed tick] at lt
    exact .inl (Nat.lt_of_le_of_lt start lt)
  rw [depositStamp] at lt
  refine .inr ⟨x,f,rfl,?_,?_⟩
  · rintro ⟨g,rfl⟩
    rw [depositStamp] at lt
    exact Nat.lt_irrefl _ lt
  intro ends
  exact Nat.not_lt_of_ge (endsBy_upper p limits ends mem) (Nat.lt_of_le_of_lt start lt)

def NoFlip (bound : Ended v → Nat) :=
  ∀ i j, active base i → active base j →
    MayPrecede u cold p bound i j → ¬ MayPrecede u cold p bound j i

theorem compatibleBounds_iff (limits : ClockLimits p C bound) :
    Compatible u cold p C ↔ NoFlip u cold p bound := by
  constructor
  · intro ok i j left right forward back
    obtain ⟨a,ma,ij⟩ := (mayPrecede_iff u cold p limits i j).mp forward
    obtain ⟨b,mb,ji⟩ := (mayPrecede_iff u cold p limits j i).mp back
    exact Nat.not_lt_of_ge (ok a ma b mb i j left right ij) ji
  intro safe a ma b mb i j left right ij
  apply Nat.le_of_not_lt
  intro ji
  exact safe i j left right ((mayPrecede_iff u cold p limits i j).mpr ⟨a,ma,ij⟩)
    ((mayPrecede_iff u cold p limits j i).mpr ⟨b,mb,ji⟩)

def boundEnvelope (bound : Ended v → Nat) (i j : Event p) :=
  links u cold p i j ∨ active base i ∧ active base j ∧ MayPrecede u cold p bound i j

theorem envelopeBounds (limits : ClockLimits p C bound) :
    envelope u cold p C = boundEnvelope u cold p bound := by
  funext i j
  apply propext
  constructor
  · rintro (step|⟨a,ma,left,right,lt⟩)
    · exact .inl step
    exact .inr ⟨left,right,(mayPrecede_iff u cold p limits i j).mpr ⟨a,ma,lt⟩⟩
  rintro (step|⟨left,right,can⟩)
  · exact .inl step
  obtain ⟨a,ma,lt⟩ := (mayPrecede_iff u cold p limits i j).mp can
  exact .inr ⟨a,ma,left,right,lt⟩

theorem worksBounds_iff (limits : ClockLimits p C bound) (R : Event p → Event p → Prop) :
    Works u cold p C R ↔ Acyclic R ∧
      ∀ i j, boundEnvelope u cold p bound i j → Chain R i j := by
  rw [envelope_iff,envelopeBounds u cold p limits]

theorem commonBounds_iff (limits : ClockLimits p C bound) :
    (∃ R, Works u cold p C R) ↔
      (∀ e : Ended v, bound e ≤ e.last) ∧ NoFlip u cold p bound := by
  rw [common_iff,boundsRead_iff p limits,compatibleBounds_iff u cold p limits]

theorem boundEnvelope_works (limits : ClockLimits p C bound)
    (endAt : ∀ e : Ended v, bound e ≤ e.last) (safe : NoFlip u cold p bound) :
    Works u cold p C (boundEnvelope u cold p bound) := by
  rw [← envelopeBounds u cold p limits]
  exact envelopeWorks u cold p C ((boundsRead_iff p limits).mpr endAt)
    ((compatibleBounds_iff u cold p limits).mpr safe)

#assert_proof_axioms endsBy_upper
#assert_proof_axioms boundsRead_iff
#assert_proof_axioms mayPrecede_iff
#assert_proof_axioms compatibleBounds_iff
#assert_proof_axioms envelopeBounds
#assert_proof_axioms worksBounds_iff
#assert_proof_axioms commonBounds_iff
#assert_proof_axioms boundEnvelope_works
#print axioms commonBounds_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
