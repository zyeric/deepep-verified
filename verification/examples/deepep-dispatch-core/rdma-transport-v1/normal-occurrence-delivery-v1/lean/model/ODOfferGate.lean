import CommVerify.ProofAudit

/-! A sampling function for the final retirement probe. Inputs are the
blank bits just before the probe, the two owner positions and an arbitrary
proposal. The function does not inspect a trace or an acceptance result. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.OfferGate

abbrev Lane := Fin 32
abbrev Owner := Fin 2
abbrev Values := Lane → Option Nat

variable (a : Owner → Lane) (b : Lane → Bool) (seed : Values)

/-- If any request exists, fill only those owners that have no request yet. -/
def supply (a : Owner → Lane) (b : Lane → Bool) (seed : Values) (l : Lane) : Option Nat :=
  if (∃ k : Lane, b k ≠ true ∨ seed k = some 0) ∧
     b l = true ∧ (∃ s : Owner, l = a s)
  then some 0 else seed l

def Ready (a : Owner → Lane) (b : Lane → Bool) (x : Values) : Prop :=
  (∃ l : Lane, b l ≠ true ∨ x l = some 0) →
  ∀ s : Owner, b (a s) = true → x (a s) = some 0

theorem ready : Ready a b (supply a b seed) := by
  rintro ⟨k,h⟩ s gap
  by_cases fire : ∃ j : Lane, b j ≠ true ∨ seed j = some 0
  · exact ite_eq_left ⟨fire,gap,s,rfl⟩
  have keep : supply a b seed k = seed k :=
    ite_eq_right (fun yes => fire yes.1)
  rw [keep] at h
  exact False.elim (fire ⟨k,h⟩)

theorem fixed_iff : supply a b seed = seed ↔ Ready a b seed := by
  constructor
  · intro fixed
    have safe := ready a b seed
    rwa [fixed] at safe
  intro safe
  funext l
  unfold supply
  split
  · rename_i h
    obtain ⟨fire,gap,s,rfl⟩ := h
    exact (safe fire s gap).symm
  rfl

theorem idempotent : supply a b (supply a b seed) = supply a b seed :=
  (fixed_iff a b _).mpr (ready a b seed)

/-- Every changed sample belongs to an owner that lacked a request.
In particular this cannot edit a third lane, or a nonempty owner. -/
theorem change {l : Lane} (diff : supply a b seed l ≠ seed l) :
    (∃ s : Owner, l = a s) ∧ b l = true ∧ seed l ≠ some 0 ∧
    supply a b seed l = some 0 := by
  unfold supply at diff ⊢
  split at diff
  · rename_i h
    exact ⟨h.2.2,h.2.1,Ne.symm diff,ite_eq_left h⟩
  exact False.elim (diff rfl)

/-- Among extensions that keep every proposed zero, every change made by
supply is forced. Discarding a proposed zero is outside this comparison. -/
theorem forced (x : Values) (keep : ∀ k, seed k = some 0 → x k = some 0)
    (safe : Ready a b x) {l : Lane} (diff : supply a b seed l ≠ seed l) :
    x l = some 0 := by
  unfold supply at diff
  split at diff
  · rename_i h
    obtain ⟨⟨k,hk⟩,gap,s,rfl⟩ := h
    exact safe ⟨k,hk.imp_right (keep k)⟩ s gap
  exact False.elim (diff rfl)

#assert_proof_axioms ready
#assert_proof_axioms fixed_iff
#assert_proof_axioms idempotent
#assert_proof_axioms change
#assert_proof_axioms forced
#print axioms forced

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.OfferGate
