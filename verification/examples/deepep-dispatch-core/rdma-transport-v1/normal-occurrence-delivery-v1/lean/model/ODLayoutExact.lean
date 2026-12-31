import ODLayoutMask

/-!
Exact domain conditions. A correct table can omit an out-of-range
position. Use coverage of the live input separately. Width zero is
allowed in the arithmetic model only, independently of the host gate.
-/
namespace Q1.OccurrenceDelivery.LayoutSource
open RankBlocks

variable {b : Batch} {p : Tok} {w e total : Nat}

theorem hit_owns (z : Dest) : hit z w e ↔ Owns (uniformLayout w) z e := by
  by_cases zero : w = 0
  · subst w
    simp [hit,Owns,uniformLayout,Uniform.lower]
  · exact hit_iff (by omega) z

theorem offset_owns (ok : e = invalid ∨ e < 2147483648)
    (small : w * 16 < 2147483648) (z : Dest) :
    offset z.1 w e = some z.2.val ↔ Owns (uniformLayout w) z e :=
  (offset_hit ok small z).trans (hit_owns z)

theorem offset_exists (ok : e = invalid ∨ e < 2147483648)
    (small : w * 16 < 2147483648) :
    (∃ z : Dest, offset z.1 w e = some z.2.val) ↔ e < w * 16 := by
  simp only [offset_owns ok small,uniformRange_iff]

theorem offset_owner (ok : e = invalid ∨ e < 2147483648)
    (small : w * 16 < 2147483648) (range : e < w * 16) (z : Dest) :
    offset z.1 w e = some z.2.val ↔ z = owner (uniformLayout w) e :=
  (offset_hit ok small z).trans (hit_owner range z)

theorem exact_mask (ok : Legal b) (hp : InBatch b p)
    (small : w * 16 < 2147483648) (z : Dest) :
    (mask z.1 w (b.idx p)).val.testBit z.2.val = true ↔ Chosen b (uniformLayout w) z p := by
  rw [mask_count,count_slots ok hp small z]
  simp only [slots,List.length_pos_iff_exists_mem,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq,hit_owns,Chosen,hp]

def Covered (b : Batch) (w : Nat) : Prop :=
  ∀ p, InBatch b p → ∀ k, b.idx p k ≠ invalid → b.idx p k < w * 16

theorem exact_coverage (ok : Legal b) (small : w * 16 < 2147483648) :
    Covered b w ↔ ∀ p, InBatch b p → ∀ k, b.idx p k ≠ invalid →
      ∃ z : Dest, offset z.1 w (b.idx p k) = some z.2.val ∧
        ∀ y : Dest, offset y.1 w (b.idx p k) = some y.2.val → y = z := by
  constructor
  · intro h p hp k live
    have test := offset_owner (ok p hp k).1 small (h p hp k live)
    exact ⟨owner (uniformLayout w) (b.idx p k),(test _).mpr rfl,fun y => (test y).mp⟩
  · intro h p hp k live
    obtain ⟨z,found,_⟩ := h p hp k live
    exact (offset_exists (ok p hp k).1 small).mp ⟨z,found⟩

theorem coverage_iff (ok : Legal b) (small : w * 16 < 2147483648) :
    Routing b (uniformLayout w) ↔ Covered b w := by
  rw [uniformRouting_iff]
  exact ⟨fun h => h.2.2,fun range => ⟨ok,small,range⟩⟩

theorem full_domain_iff (total : Nat) (small : total < 2147483648) :
    (∀ e, e < total → ∃ z : Dest, offset z.1 (total / 16) e = some z.2.val) ↔
      total % 16 = 0 := by
  have fits : total / 16 * 16 < 2147483648 := by omega
  constructor
  · intro h
    by_cases rem : total % 16 = 0
    · exact rem
    · let tail := total / 16 * 16
      have lt : tail < total := by unfold tail; omega
      have lt' := (offset_exists (Or.inr (Nat.lt_trans lt small)) fits).mp (h tail lt)
      exact False.elim ((Nat.lt_irrefl tail) lt')
  · intro rem e lt
    exact (offset_exists (Or.inr (Nat.lt_trans lt small)) fits).mpr (by omega)

#print axioms hit_owns
#print axioms offset_owns
#print axioms offset_exists
#print axioms offset_owner
#print axioms exact_mask
#print axioms exact_coverage
#print axioms coverage_iff
#print axioms full_domain_iff
end Q1.OccurrenceDelivery.LayoutSource
