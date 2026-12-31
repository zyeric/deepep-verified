import AMOnGraph

/-! Glue two strict causal orders along the given common events.
The right summand keeps additional logical events, the left summand
keeps the whole supplied graph. One crossing suffices because the
orders agree in both directions on the intersection. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent Program)
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

variable {L D A B : Type} {P : Program L A Nat} {Q : Program D B Nat}
    {X : Execution L Nat} {Y : Execution D Nat} {R : L → D → Prop} {N : L → Prop}

structure Order (X : Execution L Nat) (Y : Execution D Nat) (R : L → D → Prop) : Prop where
  exact : ∀ i j a b, R i a → R j b → (X.cause i j ↔ Y.cause a b)
  unique : ∀ i j a b, R i a → R j b → (i = j ↔ a = b)

abbrev Side (D : Type) (N : L → Prop) := D ⊕ Subtype N

def maps (R : L → D → Prop) (N : L → Prop) (i : L) : Side D N → Prop
  | .inl a => R i a
  | .inr j => i = j.val

def forward (X : Execution L Nat) (Y : Execution D Nat) (R : L → D → Prop) (a : D) (j : L) :=
  ∃ k b, R k b ∧ (a = b ∨ Y.cause a b) ∧ X.cause k j

def backward (X : Execution L Nat) (Y : Execution D Nat) (R : L → D → Prop) (i : L) (b : D) :=
  ∃ k a, R k a ∧ X.cause i k ∧ (a = b ∨ Y.cause a b)

def mixed (X : Execution L Nat) (Y : Execution D Nat) (R : L → D → Prop) (N : L → Prop) :
    Side D N → Side D N → Prop
  | .inl a, .inl b => Y.cause a b
  | .inl a, .inr j => forward X Y R a j.val
  | .inr i, .inl b => backward X Y R i.val b
  | .inr i, .inr j => X.cause i.val j.val

variable (l : Consistent P X) (r : Consistent Q Y) (same : Order X Y R)
local notation "mix" => mixed X Y R N

include l same in
theorem logical {i j : L} {a b : Side D N} (left : maps R N i a) (right : maps R N j b) :
    mix a b ↔ X.cause i j := by
  cases a <;> cases b <;> simp only [maps] at left right
  · exact (same.exact _ _ _ _ left right).symm
  · subst j
    refine ⟨?_,fun edge => ⟨_,_,left,.inl rfl,edge⟩⟩
    rintro ⟨k,b0,mid,ord,edge⟩
    rcases ord with eq|edge0
    · have eq' := (same.unique _ _ _ _ left mid).mpr eq
      subst k
      exact edge
    exact l.causeTrans ((same.exact _ _ _ _ left mid).mpr edge0) edge
  · subst i
    refine ⟨?_,fun edge => ⟨_,_,right,edge,.inl rfl⟩⟩
    rintro ⟨k,a0,mid,edge,ord⟩
    rcases ord with eq|edge0
    · have eq' := (same.unique _ _ _ _ mid right).mpr eq
      subst k
      exact edge
    exact l.causeTrans edge ((same.exact _ _ _ _ mid right).mpr edge0)
  subst i j
  exact Iff.rfl

include l r same in
theorem trans {a b c : Side D N} (first : mix a b) (second : mix b c) : mix a c := by
  cases a <;> cases b <;> cases c
  · exact r.causeTrans first second
  · obtain ⟨k,x,h,ord,end0⟩ := second
    refine ⟨k,x,h,.inr ?_,end0⟩
    rcases ord with rfl|step
    · exact first
    exact r.causeTrans first step
  · obtain ⟨k,x,h,ord,step⟩ := first
    obtain ⟨m,y,g,step',ord'⟩ := second
    have edge := (same.exact _ _ _ _ h g).mp (l.causeTrans step step')
    rcases ord with rfl|pre <;> rcases ord' with rfl|post
    · exact edge
    · exact r.causeTrans edge post
    · exact r.causeTrans pre edge
    exact r.causeTrans pre (r.causeTrans edge post)
  · obtain ⟨k,x,h,ord,step⟩ := first
    exact ⟨k,x,h,ord,l.causeTrans step second⟩
  · obtain ⟨k,x,h,start,ord⟩ := first
    refine ⟨k,x,h,start,.inr ?_⟩
    rcases ord with rfl|step
    · exact second
    exact r.causeTrans step second
  · obtain ⟨k,x,h,step,ord⟩ := first
    obtain ⟨m,y,g,ord',step'⟩ := second
    have rel : k = m ∨ X.cause k m := by
      rcases ord with rfl|pre <;> rcases ord' with rfl|post
      · exact .inl ((same.unique _ _ _ _ h g).mpr rfl)
      · exact .inr ((same.exact _ _ _ _ h g).mpr post)
      · exact .inr ((same.exact _ _ _ _ h g).mpr pre)
      exact .inr ((same.exact _ _ _ _ h g).mpr (r.causeTrans pre post))
    rcases rel with rfl|inner
    · exact l.causeTrans step step'
    exact l.causeTrans step (l.causeTrans inner step')
  · obtain ⟨k,x,h,step,ord⟩ := second
    exact ⟨k,x,h,l.causeTrans first step,ord⟩
  exact l.causeTrans first second

include l r in
theorem irrefl (a : Side D N) : ¬ mix a a := by
  cases a
  · exact r.causeIrrefl _
  exact l.causeIrrefl _

#assert_proof_axioms logical
#assert_proof_axioms trans
#assert_proof_axioms irrefl
#print axioms trans
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
