import W2Family

/-! A partially specified calendar can leave unlabelled events out
forever. Close this gap when the given graph represents a terminal cut.
All its events, including otherwise unobserved writes and control, must
then have returned by the bound. -/
namespace W2.Mask
open CommVerify.EventGraph
variable {E A V : Type} {P : Program E A V} {X : Execution E V}
  {mark : E → Nat → Prop} {N : Nat}

def AllAt (P : Program E A V) (X : Execution E V) (mark : E → Nat → Prop)
    (N n : Nat) (e : E) := N ≤ n ∨ Window P X mark n e

theorem entire {s : E → Prop} (all : ∀ i, s i) (P : Program E A V) (X : Execution E V) :
    program P s = P ∧ execution X s = X := by
  simp [program,execution,all]

def Ends (P : Program E A V) (X : Execution E V) (mark : E → Nat → Prop) (N : Nat) :=
  ∃ seen, Family P X mark seen ∧
    ∀ n, N ≤ n → (∀ i, seen n i) ∧ program P (seen n) = P ∧ execution X (seen n) = X

theorem bounded (ok : Consistent P X) :
    Ends P X mark N ↔ Ordered P X mark ∧ ∀ i t, mark i t → t < N := by
  constructor
  · rintro ⟨seen,f,full⟩
    exact ⟨(criterion ok).mp ⟨seen,f⟩,fun i t m =>
      (f.exactAt i t m N).mp ((full N (Nat.le_refl N)).1 i)⟩
  rintro ⟨ord,lim⟩
  let f := build ok ord
  refine ⟨AllAt P X mark N,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i t h n
    exact ⟨fun z => z.elim (Nat.lt_of_lt_of_le (lim i t h)) (f.exactAt i t h n).mp,
      fun lt => .inr ((f.exactAt i t h n).mpr lt)⟩
  · intro m n le i h
    exact h.imp (fun ge => Nat.le_trans ge le) (f.grows m n le i)
  · intro n i j edge h
    exact h.imp_right (f.past n i j edge)
  · intro n
    apply (exactRestriction ok).mpr
    intro r a rd
    exact a.imp_right (fun z => backedWindow P X mark n r z rd)
  intro n le
  have all : ∀ i, AllAt P X mark N n i := fun _ => .inl le
  exact ⟨all,entire all P X⟩

#assert_proof_axioms entire
#assert_proof_axioms bounded
end W2.Mask
