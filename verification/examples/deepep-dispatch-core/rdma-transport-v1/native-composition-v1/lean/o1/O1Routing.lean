import O1Final

/-! Row invariance applies between *given* histories. The other reader's
mask bits, lengths, cuts, publication boundaries, head lag and offers may
all differ. The only input agreement is extensional selection at d,r. -/
namespace Q1.Progress.Output
variable {B C : Launch} {v : Pair.Trace B} {w : Pair.Trace C} {d : D} {r : R}
  {n m : Nat} {e f : Item}

def Routes (B C : Launch) (d : D) (r : R) :=
  ∀ s t, wants B d r s t ↔ wants C d r s t

theorem Routes.same (h : Routes B C d r) : keys B d r = keys C d r := by
  have p : (keys B d r).Perm (keys C d r) := by
    apply (List.perm_ext_iff_of_nodup (nodup _ _ _) (nodup _ _ _)).mpr
    rintro ⟨s,t⟩
    rw [mem,mem]
    exact h s t
  apply p.eq_of_pairwise _ (sorted _ _ _) (sorted _ _ _)
  rintro ⟨s,t⟩ ⟨s',t'⟩ _ _ l g
  simp only [before] at l g
  rcases l with l|⟨rfl,l⟩ <;> rcases g with g|⟨eq,g⟩
  · exact (Nat.lt_asymm l g).elim
  · subst s'; exact (Nat.lt_irrefl _ l).elim
  · exact (Nat.lt_irrefl _ g).elim
  · exact (Nat.lt_asymm l g).elim

theorem Routes.correspond (same : Routes B C d r) (x : Actual v d r n e)
    (y : Actual w d r m f) : e.key B = f.key C ↔ e.row B d r = f.row C d r := by
  have z := x.source
  rw [same.same] at z
  constructor
  · intro eq
    rw [eq] at z
    exact ((nodup _ _ _).getElem?_inj (List.getElem?_eq_some_iff.mp z).choose).mp
      (z.trans y.source.symm)
  · intro eq
    rw [eq,y.source] at z
    exact (Option.some.inj z).symm

theorem Routes.matching (same : Routes B C d r) (x : Actual v d r n e)
    (complete : Result w d r m) :
    ∃ f, Actual w d r m f ∧ e.key B = f.key C ∧ e.row B d r = f.row C d r ∧
      ∀ g, Actual w d r m g → e.row B d r = g.row C d r → g = f := by
  obtain ⟨f,y,key,_⟩ := (complete.delivery _ _).mp ((same _ _).mp x.eligible)
  have rowEq := (same.correspond x y).mp key.symm
  exact ⟨f,y,key.symm,rowEq,fun g z he => z.byRow y (he.symm.trans rowEq)⟩

#assert_proof_axioms Routes.same
#assert_proof_axioms Routes.correspond
#assert_proof_axioms Routes.matching
end Q1.Progress.Output
