import BReceipt

namespace Q1.Progress.Native.Joint
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
variable {q i j k n m p l h t v z b e f : Nat}

/-- Ruling out a later installation alone leaves a gap at token admission.
For the whole interval through this row's crossing store, even a *packed*
successor with that residue would violate the original sender window. -/
theorem exclusive (bound : (u.state f).heads s d ≤ q)
    {q' : Nat} (old : q < q') (slot : q%4 = q'%4) :
    ¬ ((u.state f).tx s).permit a s d q' ∧
    ¬ CreditBridge.Hold u d s f q' ∧ ¬ CreditBridge.covered (u.state f) d s q' ∧
    ∀ t, t ∈ a.tokens d s → a.ticket d s t = q' → ((u.state f).tx s).packed t = false := by
  have tx := (u.sound f).tx s
  have never : ¬ ((u.state f).tx s).permit a s d q' := by
    intro permit
    have gap := (old_slot old slot).1
    have room := tx.room d q' permit
    omega
  refine ⟨never,fun held => never (((tx.lane d).holder _ held).1),
    fun mark => never ((tx.lane d).marked _ mark),?_⟩
  intro t hit eq
  exact Bool.eq_false_iff.mpr fun pack => never ⟨t,hit,pack,eq⟩

theorem Ballot.protected (out : Ballot u d s r q m j p l b e z k)
    (hi : f ≤ z) {q' : Nat} (old : q < q') (slot : q%4 = q'%4) :
    ¬ ((u.state f).tx s).permit a s d q' ∧
    ¬ CreditBridge.Hold u d s f q' ∧ ¬ CreditBridge.covered (u.state f) d s q' ∧
    ∀ t, t ∈ a.tokens d s → a.ticket d s t = q' → ((u.state f).tx s).packed t = false :=
  exclusive (Nat.le_trans ((u.grows hi).link d s).applied
    (out.path.current z (by have := out.path.clocks; omega) (Nat.le_refl _)).1) old slot

theorem Ballot.slot (out : Ballot u d s r q m j p l b e z k)
    (lo : b ≤ f) (hi : f ≤ z) :
    CreditBridge.present (u.state f) d s q ∧
    ∀ t, t ∈ a.tokens d s → q < a.ticket d s t → q%4 = a.ticket d s t%4 →
      ((u.state f).tx s).packed t = false :=
  ⟨out.resident _ lo hi,fun t hit old slot => (out.protected hi old slot).2.2.2 t hit rfl⟩

theorem markOf (cold : u.state 0 = World.initial a)
    (on : CreditBridge.covered (u.state n) d s q) :
    ∃ i, i < n ∧ CreditBridge.Mark u d s i q := by
  induction n with
  | zero =>
    rw [cold] at on
    change q < 0 ∨ (0 : BitVec 32).getLsbD (q-0) = true at on
    simp at on
  | succ n ih =>
    by_cases prev : CreditBridge.covered (u.state n) d s q
    · obtain ⟨i,early,x⟩ := ih prev
      exact ⟨i,by omega,x⟩
    · exact ⟨n,by omega,prev,on⟩

theorem markUnique (aMark : CreditBridge.Mark u d s i q) (bMark : CreditBridge.Mark u d s j q) :
    i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact (bMark.1 (CreditBridge.coveredMono u d s lt aMark.2)).elim
  · exact eq
  · exact (aMark.1 (CreditBridge.coveredMono u d s gt bMark.2)).elim

theorem packUnique (aPack : CreditBridge.Pack u s t i) (bPack : CreditBridge.Pack u s t j) :
    i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact (Bool.false_ne_true (bPack.1.symm.trans (CreditBridge.packedMono u s lt aPack.2))).elim
  · exact eq
  · exact (Bool.false_ne_true (aPack.1.symm.trans (CreditBridge.packedMono u s gt bPack.2))).elim

theorem ticketUnique {t t' : Nat} (h : t ∈ a.tokens d s) (k : t' ∈ a.tokens d s)
    (eq : a.ticket d s t = a.ticket d s t') : t = t' := by
  have left := a.lookup h
  have right := a.lookup k
  have same : (a.tokens d s)[a.ticket d s t]? = (a.tokens d s)[a.ticket d s t']? := by rw [eq]
  rw [List.getElem?_eq_getElem (a.ticket_lt h),List.getElem?_eq_getElem (a.ticket_lt k)] at same
  exact left.symm.trans ((Option.some.inj same).trans right)

#assert_proof_axioms exclusive
#assert_proof_axioms Ballot.protected
#assert_proof_axioms Ballot.slot
#assert_proof_axioms markOf
#assert_proof_axioms markUnique
#assert_proof_axioms packUnique
#assert_proof_axioms ticketUnique
end Q1.Progress.Native.Joint
