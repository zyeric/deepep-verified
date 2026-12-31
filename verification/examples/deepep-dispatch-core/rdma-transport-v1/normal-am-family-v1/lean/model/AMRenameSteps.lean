import AMRenameOrder
import AMFieldOrder

/-! Field dependencies and arbitrary transitive closures along
the label correspondence on a finished trace. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Shift
open _root_.W2.Stream (Posting Event load fill pull deposit take store stage emit)
open Channel
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {p q : Posting v} {i i' : Event p} {j j' : Event q}

theorem Rel.edgeForward (a : Rel p q i j) (b : Rel p q i' j')
    (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (e : FieldOrder.Edge p i i') : FieldOrder.Edge q j j' := by
  cases e with
  | input x f =>
    have l : j = load q x f := a.only rfl
    have r : j' = fill q x f := b.only rfl
    rw [l,r]
    exact .input x f
  | post x f =>
    let y : q.Written := ⟨x.val,everySent cold done q x.val⟩
    have l : j = pull q y.val f := a.only rfl
    have r : j' = deposit q y f := b.only rfl
    rw [l,r]
    exact .post y f
  | save x w =>
    have l : j = take q x (.x w) := a.only rfl
    have r : j' = store q x w := b.only rfl
    rw [l,r]
    exact .save x w
  | arg x w =>
    have l : j = stage q x w := a.only rfl
    have r : j' = emit q x (.x w) := b.only rfl
    rw [l,r]
    exact .arg x w
  | scalar x t f hit =>
    have l : j = take q x t := a.only rfl
    have r : j' = emit q x f := b.only rfl
    rw [l,r]
    exact .scalar x t f hit

theorem Rel.edge (a : Rel p q i j) (b : Rel p q i' j')
    (cold : v.state 0 = Pair.initial B) (done : v.Finished n) :
    FieldOrder.Edge p i i' ↔ FieldOrder.Edge q j j' :=
  ⟨a.edgeForward b cold done,a.swap.edgeForward b.swap cold done⟩

theorem Rel.steps (a : Rel p q i j) (b : Rel p q i' j') (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (done : v.Finished n) :
    FieldOrder.steps u cold p i i' ↔ FieldOrder.steps u cold q j j' :=
  or_congr (a.basis b u cold done) (a.edge b cold done)

variable {R : Event p → Event p → Prop} {T : Event q → Event q → Prop}

theorem Rel.chainAlong (a : Rel p q i j) (b : Rel p q i' j')
    (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (convert : ∀ i j i' j', Rel p q i j → Rel p q i' j' → R i i' → T j j')
    (path : Chain R i i') : Chain T j j' := by
  induction path generalizing j j' with
  | edge e => exact .edge (convert _ _ _ _ a b e)
  | @join x y z _ _ left right =>
    obtain ⟨_,pair⟩ := Shift.total cold done q y
    exact .join (left a pair) (right pair b)

theorem Rel.chain (a : Rel p q i j) (b : Rel p q i' j')
    (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (convert : ∀ i j i' j', Rel p q i j → Rel p q i' j' → (R i i' ↔ T j j')) :
    Chain R i i' ↔ Chain T j j' :=
  ⟨a.chainAlong b cold done (fun _ _ _ _ x y => (convert _ _ _ _ x y).mp),
    a.swap.chainAlong b.swap cold done (fun _ _ _ _ x y => (convert _ _ _ _ x.swap y.swap).mpr)⟩

#assert_proof_axioms Rel.edgeForward
#assert_proof_axioms Rel.edge
#assert_proof_axioms Rel.steps
#assert_proof_axioms Rel.chainAlong
#assert_proof_axioms Rel.chain
#print axioms Rel.steps
#print axioms Rel.chain
end Q1.Progress.Output.Dispatch.Late.Night.AM.Shift
