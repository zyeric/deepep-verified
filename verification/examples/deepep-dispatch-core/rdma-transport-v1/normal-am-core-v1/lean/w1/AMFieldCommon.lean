import AMSelectedOrder
import AMMaximal

/-! A common program for real field dependencies. Existence is the
same as with full links. The required order for a given program can
be strictly smaller. We only ask for the actual calendars here. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open _root_.W2.Stream (Issue Posting Event active)
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    (C : (Issue v → Nat) → Prop) {R : Event p → Event p → Prop}
local notation "trial" => raw u.bytes cold p
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "chosen" => steps u cold p
local notation "wide" => MaxWindow u cold p
local notation "short" => MaxStrict u cold p

abbrev WorksF (R : Event p → Event p → Prop) := WorksFor u cold p chosen C R
abbrev envelopeF := envelopeFor u cold p chosen C

theorem envelopeF_iff :
    WorksF u cold p C R ↔ Acyclic R ∧
      ∀ i j, envelopeF u cold p C i j → Chain R i j :=
  worksFor_iff u cold p chosen C (basisKept u cold p)

theorem sameExistence :
    (∃ T, WorksF u cold p C T) ↔ (∃ T, Works u cold p C T) :=
  selectedPost_iff u cold p chosen C (basisKept u cold p) (inLinks u cold p)
    (fun x f => .inr (.post x f))

theorem commonF_iff :
    (∃ T, WorksF u cold p C T) ↔ (∀ a, C a → ByRead p a) ∧ Compatible u cold p C :=
  (sameExistence u cold p C).trans (common_iff u cold p C)

theorem envelopeFWorks (bound : ∀ a, C a → ByRead p a) (agree : Compatible u cold p C) :
    WorksF u cold p C (envelopeF u cold p C) :=
  selectedWorks u cold p chosen C (basisKept u cold p) (inLinks u cold p)
    (fun a ma i j h => coarseLinks u.bytes cold p a (bound a ma) i j (inLinks u cold p i j h))
    agree

theorem fullToField (ok : Works u cold p C R) : WorksF u cold p C R :=
  ⟨fun i j h => ok.1 i j (inLinks u cold p i j h),ok.2.1,
    fun X sat a ma => (ok.2.2 X sat a ma).2⟩

/-- The explicit smaller relation has only true field edges, the
same-address basis and the two sets of active strict comparisons. -/
def twoFields (i j : Event p) :=
  chosen i j ∨ active base i ∧ active base j ∧
    (stamp (trial Issue.start) i < stamp (trial Issue.start) j ∨
      stamp (trial startPlusOne) i < stamp (trial startPlusOne) j)

theorem fieldsSub : ∀ i j, twoFields u cold p i j → twoOrder u cold p i j := by
  rintro i j (h|h)
  · exact .inl (inLinks u cold p i j h)
  exact .inr h

theorem twoFieldsEq (sub : ∀ a, C a → wide a) (first : C Issue.start) (plus : C startPlusOne) :
    envelopeF u cold p C = twoFields u cold p := by
  funext i j
  apply propext
  constructor
  · rintro (h|⟨a,ma,left,right,edge⟩)
    · exact .inl h
    refine .inr ⟨left,right,?_⟩
    exact (maxSplit u cold p (sub a ma) i j left edge).elim Or.inl (fun same => .inr same.2.2)
  rintro (h|⟨left,right,lt|lt⟩)
  · exact .inl h
  · exact .inr ⟨Issue.start,first,left,right,lt⟩
  exact .inr ⟨startPlusOne,plus,left,right,lt⟩

theorem maxFieldsEq : envelopeF u cold p wide = twoFields u cold p :=
  twoFieldsEq u cold p wide (fun _ h => h) (startStrict u cold p).1 (plusStrict u cold p).1

theorem strictFieldsEq : envelopeF u cold p short = twoFields u cold p :=
  twoFieldsEq u cold p short (fun _ h => h.1) (startStrict u cold p) (plusStrict u cold p)

theorem maxFieldOrder_iff :
    WorksF u cold p wide R ↔ Acyclic R ∧ ∀ i j, twoFields u cold p i j → Chain R i j := by
  rw [envelopeF_iff,maxFieldsEq]

theorem strictFieldOrder_iff :
    WorksF u cold p short R ↔ Acyclic R ∧ ∀ i j, twoFields u cold p i j → Chain R i j := by
  rw [envelopeF_iff,strictFieldsEq]

theorem maxWorksF : WorksF u cold p wide (twoFields u cold p) := by
  rw [← maxFieldsEq u cold p]
  exact envelopeFWorks u cold p wide (fun _ h => maxRead u cold p h) (maxCompatible u cold p)

theorem sameMaxFields (T : Event p → Event p → Prop) :
    WorksF u cold p wide T ↔ WorksF u cold p short T :=
  (maxFieldOrder_iff u cold p).trans (strictFieldOrder_iff u cold p).symm

theorem maxStrictWorksF : WorksF u cold p short (twoFields u cold p) :=
  (sameMaxFields u cold p _).mp (maxWorksF u cold p)

theorem leastFields (ok : WorksF u cold p wide R) {i j}
    (path : Chain (twoFields u cold p) i j) : Chain R i j :=
  replaceEdges ((maxFieldOrder_iff u cold p).mp ok).2 path

theorem twoFields_iff :
    WorksF u cold p C (twoFields u cold p) ↔ ∀ a, C a → wide a := by
  have full := maxWorksF u cold p
  constructor
  · rintro ⟨g,witness,all⟩
    apply (withStart_iff u cold p C).mp
    apply (sameExistence u cold p (WithStart C)).mp
    refine ⟨twoFields u cold p,g,witness,?_⟩
    rintro X ok a (rfl|ma)
    · exact full.2.2 X ok _ (startStrict u cold p).1
    exact all X ok a ma
  intro sub
  exact ⟨full.1,full.2.1,fun X sat a ma => full.2.2 X sat a (sub a ma)⟩

theorem twoFieldsCommon_iff (reach : StartsAvailable p C) :
    (∃ T, WorksF u cold p C T) ↔ WorksF u cold p C (twoFields u cold p) :=
  (sameExistence u cold p C).trans
    ((maxCommon_iff u cold p C reach).trans (twoFields_iff u cold p C).symm)

#assert_proof_axioms envelopeF_iff
#assert_proof_axioms sameExistence
#assert_proof_axioms commonF_iff
#assert_proof_axioms envelopeFWorks
#assert_proof_axioms fullToField
#assert_proof_axioms fieldsSub
#assert_proof_axioms twoFieldsEq
#assert_proof_axioms maxFieldsEq
#assert_proof_axioms strictFieldsEq
#assert_proof_axioms maxFieldOrder_iff
#assert_proof_axioms strictFieldOrder_iff
#assert_proof_axioms maxWorksF
#assert_proof_axioms sameMaxFields
#assert_proof_axioms maxStrictWorksF
#assert_proof_axioms leastFields
#assert_proof_axioms twoFields_iff
#assert_proof_axioms twoFieldsCommon_iff
#print axioms commonF_iff
#print axioms maxWorksF
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
