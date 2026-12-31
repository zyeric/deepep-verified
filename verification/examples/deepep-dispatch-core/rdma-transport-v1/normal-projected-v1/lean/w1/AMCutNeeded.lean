import AMCutOrder
import AMMandatory

/-! Exact order tests for Results and consistency at every restriction.
A required path need not be a required direct edge. Single deletion
from flow isolates the direct edges in their intersection. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
open CommVerify.EventGraph (Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting)
open Reuse (dropPair)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "old" => flow u cold p

def Both (R : Event p → Event p → Prop) :=
  ∀ X, Consistent (ordered (program sch) R) X →
    Results u cold p R X ∧ ∀ k, Valid sch R X k

def JointEdge (i j : Event p) :=
  Mandatory u cold p i j ∨ (basis (program sch) i j ∧ Later sch i j)

theorem both_iff (sub : ∀ i j, R i j → old i j) :
    Both u cold p R ↔ ResultOrder u cold p R ∧ ∀ r w, Later sch r w → Chain R r w := by
  rw [← universalResults u cold p sub,← all_iff (_root_.W2.Stream.spans u.bytes cold p)
    (Deps.chronological u cold p sub)]
  exact ⟨fun h => ⟨fun _ ok => (h _ ok).1,fun _ ok => (h _ ok).2⟩,
    fun h _ ok => ⟨h.1 _ ok,h.2 _ ok⟩⟩

theorem localDrop (test : Event p → Event p → Prop)
    (loc : ∀ i j, test i j → localOrder (program sch) i j) (a b : Event p) :
    (∀ i j, test i j → Chain (dropPair old a b) i j) ↔ ¬ (basis (program sch) a b ∧ test a b) := by
  have sub : ∀ x y, dropPair old a b x y → old x y := fun _ _ h => h.1
  constructor
  · rintro reach ⟨key,hit⟩
    exact (Deps.localDirect u cold p key _ sub (reach a b hit)).2 rfl rfl
  intro allowed
  by_cases key : basis (program sch) a b
  · intro i j hit
    refine .edge ⟨.inl (loc i j hit),?_⟩
    intro left right
    subst i j
    exact allowed ⟨key,hit⟩
  have keep : ∀ i j, basis (program sch) i j → dropPair old a b i j := by
    intro i j h
    refine ⟨.inl h.1,?_⟩
    intro left right
    subst i j
    exact key h
  exact fun i j h =>
    basis_generates (Clocked.serial sch) (trace_ranked u.bytes cold p) keep i j (loc i j h)

theorem atDelete (k : Nat) (a b : Event p) :
    ClosedAt sch (dropPair old a b) k ↔ ¬ (basis (program sch) a b ∧ Straddles sch k a b) := by
  have sub : ∀ i j, dropPair old a b i j → old i j := fun _ _ h => h.1
  rw [at_iff (_root_.W2.Stream.spans u.bytes cold p) (Deps.chronological u cold p sub)]
  exact localDrop u cold p (Straddles sch k)
    (fun _ _ h => ⟨h.later.earlier,h.2.2.1.symm,.inr ⟨h.1,h.2.1⟩⟩) a b

theorem allDelete (a b : Event p) :
    ClosedAll sch (dropPair old a b) ↔ ¬ (basis (program sch) a b ∧ Later sch a b) := by
  have sub : ∀ i j, dropPair old a b i j → old i j := fun _ _ h => h.1
  rw [all_iff (_root_.W2.Stream.spans u.bytes cold p) (Deps.chronological u cold p sub)]
  exact localDrop u cold p (Later sch)
    (fun _ _ h => ⟨h.earlier,h.2.2.1.symm,.inr ⟨h.1,h.2.1⟩⟩) a b

theorem jointSingle_iff (a b : Event p) :
    Both u cold p (dropPair old a b) ↔ ¬ JointEdge u cold p a b := by
  have result := singleDrop_iff u cold p a b
  have cuts := allDelete u cold p a b
  constructor
  · intro h
    exact fun e => e.elim (result.mp (fun _ ok => (h _ ok).1))
      (cuts.mp (fun _ ok => (h _ ok).2))
  intro absent X ok
  exact ⟨result.mpr (fun e => absent (.inl e)) X ok,cuts.mpr (fun e => absent (.inr e)) X ok⟩

theorem jointMandatory_iff (a b : Event p) :
    JointEdge u cold p a b ↔ ∀ R : Event p → Event p → Prop,
      (∀ i j, R i j → old i j) → Both u cold p R → R a b := by
  constructor
  · rintro (test|⟨key,pair⟩) S sub good
    · exact mustKeep u cold p sub (fun _ ok => (good _ ok).1) a b test
    exact Deps.localDirect u cold p key S sub (((both_iff u cold p sub).mp good).2 a b pair)
  intro all
  apply Classical.byContradiction
  intro absent
  have hit := all (dropPair old a b) (fun _ _ h => h.1) ((jointSingle_iff u cold p a b).mpr absent)
  exact hit.2 rfl rfl

#assert_proof_axioms both_iff
#assert_proof_axioms localDrop
#assert_proof_axioms atDelete
#assert_proof_axioms allDelete
#assert_proof_axioms jointSingle_iff
#assert_proof_axioms jointMandatory_iff
#print axioms both_iff
#print axioms jointMandatory_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
