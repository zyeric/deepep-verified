import W2POSparseHost

/-! Carry a separating predecessor-closed and RF-backed set through
both appends and a one-way C-to-B bridge. The two labels below are
partial. No event outside this pair receives a prescribed timestamp. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open DHost.Append (Node)
open _root_.W2.Mask (Past Backed Family criterion backward)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def Split (g : Graph) (early late : g.E) :=
  ∃ s, s early ∧ ¬ s late ∧ Past g.x s ∧ Backed g.p g.x s

def PairMark {E : Type} (early late : E) (first last : Nat) (e : E) (t : Nat) :=
  (e = early ∧ t = first) ∨ (e = late ∧ t = last)

namespace Split
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {i j : g.E}

theorem calendar (cut : Split g i j) {first last : Nat} (lt : first ≤ last) :
    ∃ seen, Family g.p g.x (PairMark i j first last) seen := by
  obtain ⟨_,old,future,past,rf⟩ := cut
  apply (criterion g.ok).mpr
  rintro _ _ _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨rfl,rfl⟩|⟨rfl,rfl⟩) path
  · exact Nat.le_refl _
  · exact lt
  · exact False.elim (future (backward rf past path old))
  · exact Nat.le_refl _

def pop (s : g.E → Prop) : Node g.E → Prop
  | .keep i => s i
  | _ => False

theorem append {d} {m : Direct.Map v d n g.E g.A}
    (inv : DHost.Inventory g.p g.x m) (cut : Split g i j) :
    Split (DHost.Append.graph g inv) (.keep i) (.keep j) := by
  obtain ⟨s,old,future,past,rf⟩ := cut
  refine ⟨pop (g := g) s,old,future,?_,?_⟩
  · intro x y edge live
    cases y with
    | keep y =>
      cases x with
      | keep x => exact past x y edge live
      | _ => exact False.elim edge
    | _ => exact False.elim live
  · intro x live rd
    cases x with
    | keep x => exact rf x live rd
    | _ => exact False.elim live

theorem readers (z : DeviceView v n u g) (endAt : Cut v n) (cut : Split g i j) :
    Split (DeviceView.bothGraph endAt z) (.keep (.keep i)) (.keep (.keep j)) :=
  append (DeviceView.inventory endAt (DeviceView.add endAt z 0) 1)
    (append (DeviceView.inventory endAt z 0) cut)

def cells (a : Graph) (s : g.E → Prop) : (Collate.graph g a).E → Prop
  | ⟨false,i⟩ => s i
  | ⟨true,_⟩ => True

theorem joined (z : DeviceView v n u g) (a : Source v n u)
    (p : Schedule (bridge z a).graph) (cut : Split g i j) :
    Split p.graph (Collate.device g a.g i) (Collate.device g a.g j) := by
  obtain ⟨s,old,future,past,rf⟩ := cut
  refine ⟨cells (g := g) a.g s,old,future,?_,?_⟩
  · refine ((bridge z a).past_iff (cells (g := g) a.g s)).mpr ?_
    constructor
    · rintro x y (lt|same)
      · exact False.elim (Nat.lt_irrefl 0 lt)
      · cases same with
        | @both k x y h =>
          cases k
          · exact past x y h
          · exact fun _ => True.intro
    · rintro _ _ ⟨_,_,_,_,_,rfl,_⟩ _
      exact True.intro
  · rintro ⟨k,x⟩ live rd
    cases k
    · exact rf x live rd
    · exact True.intro

#assert_proof_axioms calendar
#assert_proof_axioms append
#assert_proof_axioms readers
#assert_proof_axioms joined
#print axioms calendar
#print axioms joined
end Split
end Q1.Progress.Output.Dispatch.W2PO.Sparse
