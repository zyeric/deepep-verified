import AMMaxWindow

/-! The closure hypothesis used for maximality only asks that every
sent coordinate can attain its own start somewhere in the family.
Different coordinates may use different members. Empty families are
allowed. Adjoining the all-start clock gives an unconditional criterion. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open _root_.W2.Stream (Issue Posting Event Ended active deposit)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B}

/-- This does not require the other coordinates to stay unchanged. -/
def StartsAvailable (p : Posting v) (C : (Issue v → Nat) → Prop) :=
  ∀ tick, C tick → ∀ x : p.Written, ∃ a, C a ∧ a x.val = x.val.start

def WithStart (C : (Issue v → Nat) → Prop) (tick : Issue v → Nat) :=
  tick = Issue.start ∨ C tick

theorem hasAllStart (p : Posting v) {C : (Issue v → Nat) → Prop}
    (first : C Issue.start) : StartsAvailable p C :=
  fun _ _ _ => ⟨Issue.start,first,rfl⟩

/-- A stronger, literal one-coordinate reset rule also suffices. -/
theorem hasSingleReset (p : Posting v) {C : (Issue v → Nat) → Prop}
    (reset : ∀ tick, C tick → ∀ x : p.Written,
      ∃ a, C a ∧ a x.val = x.val.start ∧ ∀ i, i ≠ x.val → a i = tick i) :
    StartsAvailable p C := by
  intro tick mem x
  obtain ⟨a,ma,small,_⟩ := reset tick mem x
  exact ⟨a,ma,small⟩

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) (p : Posting v)
    (C : (Issue v → Nat) → Prop)
local notation "trial" => raw u.bytes cold p

theorem worksBelow (sub : ∀ tick, C tick → MaxWindow u cold p tick) :
    Works u cold p C (twoOrder u cold p) := by
  obtain ⟨g,witness,all⟩ := maxWorks u cold p
  exact ⟨g,witness,fun X ok a mem => all X ok a (sub a mem)⟩

/-- Necessity uses a single comparison against a stationary event.
The witness clock only has to realize start at the given issue. -/
theorem requiresMax (reach : StartsAvailable p C) (ok : ∃ R, Works u cold p C R) :
    ∀ tick, C tick → MaxWindow u cold p tick := by
  obtain ⟨read,agree⟩ := (common_iff u cold p C).mp ok
  intro tick mem
  refine ⟨fun x => (read tick mem).lower _ x.property,?_⟩
  intro x n nextAt
  obtain ⟨j,live,still,eq⟩ := nextAt.2.1
  obtain ⟨a,ma,first⟩ := reach tick mem x
  have lt : stamp (trial a) (deposit p x .domain) < stamp (trial a) j := by
    rw [depositStamp,first,stationaryStamp u cold p still a,eq]
    exact nextAt.1
  have le := agree a ma tick mem (deposit p x .domain) j
    (depositActive u.bytes cold p x .domain) live lt
  rw [depositStamp,stationaryStamp u cold p still tick,eq] at le
  exact le

theorem maxCommon_iff (reach : StartsAvailable p C) :
    (∃ R, Works u cold p C R) ↔ ∀ tick, C tick → MaxWindow u cold p tick :=
  ⟨requiresMax u cold p C reach,fun sub => ⟨_,worksBelow u cold p C sub⟩⟩

theorem strictCommon_iff (reach : StartsAvailable p C) :
    ((∀ a, C a → Delay p a) ∧ ∃ R, Works u cold p C R) ↔
      ∀ tick, C tick → MaxStrict u cold p tick := by
  constructor
  · rintro ⟨strict,good⟩ a mem
    exact ⟨requiresMax u cold p C reach good a mem,strict a mem⟩
  intro sub
  exact ⟨fun a mem => (sub a mem).2,
    ⟨_,worksBelow u cold p C (fun a mem => (sub a mem).1)⟩⟩

theorem withStart_iff :
    (∃ R, Works u cold p (WithStart C) R) ↔ ∀ a, C a → MaxWindow u cold p a := by
  have first : WithStart C Issue.start := .inl rfl
  rw [maxCommon_iff u cold p (WithStart C) (hasAllStart p first)]
  constructor
  · exact fun sub a mem => sub a (.inr mem)
  rintro sub a (rfl|mem)
  · exact (startStrict u cold p).1
  exact sub a mem

/-- Once the explicit relation has been chosen, this test needs no
closure assumption on the family. -/
theorem twoOrder_iff :
    Works u cold p C (twoOrder u cold p) ↔ ∀ a, C a → MaxWindow u cold p a := by
  refine ⟨?_,worksBelow u cold p C⟩
  rintro ⟨g,witness,all⟩
  apply (withStart_iff u cold p C).mp
  refine ⟨twoOrder u cold p,g,witness,?_⟩
  rintro X ok a (rfl|mem)
  · exact (maxWorks u cold p).2.2 X ok _ (startStrict u cold p).1
  exact all X ok a mem

theorem twoOrderCommon_iff (reach : StartsAvailable p C) :
    (∃ R, Works u cold p C R) ↔ Works u cold p C (twoOrder u cold p) :=
  (maxCommon_iff u cold p C reach).trans (twoOrder_iff u cold p C).symm

theorem twoClocks_iff (R : Event p → Event p → Prop) :
    Works u cold p (MaxWindow u cold p) R ↔
      Works u cold p (fun a => a = Issue.start ∨ a = startPlusOne) R := by
  have cap : ∀ a : Issue v → Nat, (a = Issue.start ∨ a = startPlusOne) →
      MaxWindow u cold p a := by
    rintro a (rfl|rfl)
    · exact (startStrict u cold p).1
    exact (plusStrict u cold p).1
  have eq := twoEnvelope u cold p (fun a => a = Issue.start ∨ a = startPlusOne)
    cap (.inl rfl) (.inr rfl)
  rw [envelope_iff,envelope_iff,maxEnvelope,eq]

#assert_proof_axioms hasAllStart
#assert_proof_axioms hasSingleReset
#assert_proof_axioms worksBelow
#assert_proof_axioms requiresMax
#assert_proof_axioms maxCommon_iff
#assert_proof_axioms strictCommon_iff
#assert_proof_axioms withStart_iff
#assert_proof_axioms twoOrder_iff
#assert_proof_axioms twoOrderCommon_iff
#assert_proof_axioms twoClocks_iff
#print axioms maxCommon_iff
#print axioms twoOrder_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
