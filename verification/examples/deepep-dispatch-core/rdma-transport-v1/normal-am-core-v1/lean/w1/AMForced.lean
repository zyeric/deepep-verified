import AMFieldBoundary
import AMFieldCommon

/-! Recover the exact forced causes from one nonempty candidate class.
The operation leaves every reads-from, value and coherence untouched.
There is no extra synchronization because the input schedule has no
release events. This step does not assume chronological R. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Execution Consistent Program)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Posting Event)
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

section
variable {E A V : Type} {P : Program E A V} {R : E → E → Prop}
    {X : Execution E V} {i j : E}

theorem pruneCause (free : ∀ e, ¬ P.release e) (ok : Consistent (ordered P R) X) :
    Consistent (ordered P R) (recause X (Chain R)) :=
  revise ok (fun _ _ edge => .edge edge) (fun _ _ rel _ _ => (free _ rel).elim)
    (fun a b => .join a b) (fun k path => ok.causeIrrefl k (path.causal ok))
    (fun _ _ path _ => path.causal ok)

theorem forcedPO (free : ∀ e, ¬ P.release e) (ok : Consistent (ordered P R) X) :
    (∀ Y, Consistent (ordered P R) Y → Y.cause i j) ↔ Chain R i j :=
  ⟨fun all => all _ (pruneCause free ok),fun path _ valid => path.causal valid⟩
end

namespace FieldOrder
variable {B : Launch} {v : Pair.Trace B} {n : Nat} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "rel" => ordered (program sch) R

/-- On open histories only the fields of served tickets need paths.
Unserved tickets still have the basis coverage of a faithful execution. -/
theorem openExact :
    ((∃ X, Consistent rel X) ∧ ∀ Y, Consistent rel Y → Faithful u cold p R Y) ↔
    Acyclic R ∧ ∀ i j, servedSteps u cold p i j → Chain R i j := by
  constructor
  · rintro ⟨⟨X,ok⟩,all⟩
    exact ⟨chain_free ok,fun i j edge => (forcedPO (Clocked.serial sch).noRelease ok).mp
      (fun Y good => (observation_iff u cold p good).mp (all Y good) i j edge)⟩
  rintro ⟨acyclic,paths⟩
  have cover := basis_generates (Clocked.serial sch) (trace_ranked u.bytes cold p)
    (R := Chain R) (fun i j e => paths i j (.inl e))
  have reduce {i j} (h : Chain (Chain R) i j) : Chain R i j := by
    induction h with
    | edge h => exact h
    | join _ _ ih jh => exact ih.join jh
  have basis0 : Covers (program sch) (Chain R) := fun i j e => reduce (cover i j e)
  exact ⟨⟨_,tight (_root_.W2.Stream.spans u.bytes cold p) basis0 acyclic⟩,fun Y ok =>
    (observation_iff u cold p ok).mpr (fun i j e => (paths i j e).causal ok)⟩

theorem finishedExact (done : v.Finished n) :
    ((∃ X, Consistent rel X) ∧ ∀ Y, Consistent rel Y → Faithful u cold p R Y) ↔
    Acyclic R ∧ Builds u cold p R := by
  have eq := (served_eq u cold p).mpr (fun i => by
    obtain ⟨e,hit,_⟩ := Deps.servedAt cold done i
    exact ⟨e,hit⟩)
  rw [openExact u cold p,eq]
  rfl

#assert_proof_axioms pruneCause
#assert_proof_axioms forcedPO
#assert_proof_axioms openExact
#assert_proof_axioms finishedExact
#print axioms finishedExact
end FieldOrder
end Q1.Progress.Output.Dispatch.Late.Night.AM
