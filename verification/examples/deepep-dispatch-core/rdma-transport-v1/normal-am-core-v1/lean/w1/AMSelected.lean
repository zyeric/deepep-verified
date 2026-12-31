import AMCommon
import AMFieldOrder

/-! Select required edges independently of the calendar. Covering
local conflicts already gives the actual RF cause needed to identify
the calendar test. Full cross-field paths are unnecessary for this. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent Execution)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Issue Posting Event active)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

theorem replaceEdges {E : Type} {S R : E → E → Prop} {i j : E}
    (cover : ∀ x y, S x y → Chain R x y) (path : Chain S i j) : Chain R i j := by
  induction path with
  | edge h => exact cover _ _ h
  | join _ _ left right => exact .join left right

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    (S : Event p → Event p → Prop) (C : (Issue v → Nat) → Prop)
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "trial" => raw u.bytes cold p

def WorksFor (R : Event p → Event p → Prop) :=
  (∀ i j, S i j → Chain R i j) ∧ (∃ Y, Consistent (ordered (program base) R) Y) ∧
    ∀ Y, Consistent (ordered (program base) R) Y → ∀ a, C a → CalendarAt u cold a R Y

def envelopeFor (i j : Event p) :=
  S i j ∨ ∃ a, C a ∧ active base i ∧ active base j ∧ stamp (trial a) i < stamp (trial a) j

theorem generatedFor (keep : ∀ i j, basis (program base) i j → S i j)
    (g : ∀ i j, S i j → Chain R i j) : Covers (program base) (Chain R) := by
  have cov := basis_generates (Clocked.serial base) (trace_ranked u.bytes cold p) keep
  exact fun i j pair => replaceEdges g (cov i j pair)

theorem calendarCovered (tick : Issue v → Nat) (cov : Covers (program base) (Chain R))
    (ok : Consistent (ordered (program base) R) X) :
    CalendarAt u cold tick R X ↔ NoBack (trial tick) X := by
  unfold CalendarAt
  rw [calendar ok (s := trial tick) rfl]
  refine ⟨And.right,fun safe => ⟨?_,safe⟩⟩
  have actual := localReads (_root_.W2.Stream.spans u.bytes cold p) ok
    (fun i j step => (cov i j step).causal ok)
  intro r rd
  have hit := actual r rd
  rw [hit.source]
  refine safe _ _ ?_ ?_ hit.earlier
  · change (ordered (program base) R).access ((base).fromWrite r) ≠ .other
    rw [hit.write]
    decide
  change (trial tick).access r ≠ .other
  rw [rd]
  decide

theorem worksFor_iff (keep : ∀ i j, basis (program base) i j → S i j) :
    WorksFor u cold p S C R ↔ Acyclic R ∧
      ∀ i j, envelopeFor u cold p S C i j → Chain R i j := by
  have h := _root_.W2.Stream.spans u.bytes cold p
  constructor
  · rintro ⟨g,⟨_,ok⟩,all⟩
    have safe := chain_free ok
    have cov := generatedFor u cold p S keep g
    refine ⟨safe,?_⟩
    rintro i j (step|⟨a,ma,l,r,lt⟩)
    · exact g i j step
    exact (allNoBack_iff (t := trial a) h cov safe).mp
      (fun Y sat => (calendarCovered u cold p a cov sat).mp (all Y sat a ma)) i j l r lt
  rintro ⟨safe,cover⟩
  have g : ∀ i j, S i j → Chain R i j := fun i j step => cover i j (.inl step)
  have cov := generatedFor u cold p S keep g
  refine ⟨g,⟨_,tight h cov safe⟩,?_⟩
  intro Y ok a ma
  apply (calendarCovered u cold p a cov ok).mpr
  exact (allNoBack_iff (t := trial a) h cov safe).mpr
    (fun i j l r lt => cover i j (.inr ⟨a,ma,l,r,lt⟩)) Y ok

theorem linksWorks_iff :
    WorksFor u cold p (links u cold p) C R ↔ Works u cold p C R := by
  exact (worksFor_iff u cold p (links u cold p) C (R := R) (fun _ _ h => .inl h)).trans
    (envelope_iff u cold p C (R := R)).symm

theorem leastFor (keep : ∀ i j, basis (program base) i j → S i j)
    (ok : WorksFor u cold p S C R) {i j : Event p} (path : Chain (envelopeFor u cold p S C) i j) :
    Chain R i j :=
  replaceEdges ((worksFor_iff u cold p S C keep).mp ok).2 path

theorem witnessFor (keep : ∀ i j, basis (program base) i j → S i j)
    (ok : WorksFor u cold p S C R) :
    Consistent (ordered (program base) R) (least base R) :=
  tight (_root_.W2.Stream.spans u.bytes cold p) (generatedFor u cold p S keep ok.1)
    ((worksFor_iff u cold p S C keep).mp ok).1

#assert_proof_axioms replaceEdges
#assert_proof_axioms generatedFor
#assert_proof_axioms calendarCovered
#assert_proof_axioms worksFor_iff
#assert_proof_axioms linksWorks_iff
#assert_proof_axioms leastFor
#assert_proof_axioms witnessFor
#print axioms worksFor_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
