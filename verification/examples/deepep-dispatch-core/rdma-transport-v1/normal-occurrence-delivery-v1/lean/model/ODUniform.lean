import Init

/- Arithmetic for contiguous, equally wide intervals in row-major order.
   The specialization to two domains and eight readers uses the operand
   order of Nvl.Pack.beginAt. This module does not define validity or routing. -/
namespace Q1.OccurrenceDelivery.Uniform

variable {m n w e : Nat}

def lower (d : Fin m) (r : Fin n) (width : Nat) : Nat :=
  (n * d.val + r.val) * width

theorem bucket_iff (q : Nat) (hw : 0 < w) :
    q * w ≤ e ∧ e < q * w + w ↔ e / w = q := by
  rw [Nat.div_eq_iff hw]
  omega

theorem rank_lt (d : Fin m) (r : Fin n) : n * d.val + r.val < m * n := by
  have step := Nat.mul_le_mul_left n (Nat.succ_le_of_lt d.isLt)
  rw [Nat.mul_succ, Nat.mul_comm n m] at step
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) step

theorem end_le (d : Fin m) (r : Fin n) (width : Nat) :
    lower d r width + width ≤ m * n * width := by
  have step := Nat.mul_le_mul_right width (Nat.succ_le_of_lt (rank_lt d r))
  rw [Nat.succ_mul] at step
  exact step

theorem bound {d : Fin m} {r : Fin n} (h : e < lower d r w + w) :
    e < m * n * w :=
  Nat.lt_of_lt_of_le h (end_le d r w)

theorem width_pos (h : e < m * n * w) : 0 < w :=
  Nat.pos_of_ne_zero (by intro hz; simp [hz] at h)

theorem rank_bound (h : e < m * n * w) : e / w < m * n :=
  (Nat.div_lt_iff_lt_mul (width_pos h)).mpr h

theorem readers_pos (h : e < m * n * w) : 0 < n :=
  Nat.pos_of_ne_zero (by intro hz; simp [hz] at h)

/-- The range proof already implies positive divisors. -/
def owner (h : e < m * n * w) : Fin m × Fin n :=
  (⟨e / w / n, (Nat.div_lt_iff_lt_mul (readers_pos h)).mpr (rank_bound h)⟩,
   ⟨e / w % n, Nat.mod_lt _ (readers_pos h)⟩)

theorem owner_iff (h : e < m * n * w) (d : Fin m) (r : Fin n) :
    lower d r w ≤ e ∧ e < lower d r w + w ↔ (d, r) = owner h := by
  unfold lower
  rw [bucket_iff _ (width_pos h)]
  constructor
  · intro he
    apply Prod.ext
    · apply Fin.ext
      change d.val = e / w / n
      rw [he, Nat.mul_add_div (readers_pos h), Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    · apply Fin.ext
      change r.val = e / w % n
      rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  · intro hp
    have eq := congrArg (fun p : Fin m × Fin n => n * p.1.val + p.2.val) hp
    exact (Nat.div_add_mod (e / w) n).symm.trans eq.symm

theorem owner_hit (h : e < m * n * w) :
    lower (owner h).1 (owner h).2 w ≤ e ∧ e < lower (owner h).1 (owner h).2 w + w :=
  (owner_iff h (owner h).1 (owner h).2).mpr rfl

theorem unique {d d' : Fin m} {r r' : Fin n}
    (a : lower d r w ≤ e ∧ e < lower d r w + w)
    (b : lower d' r' w ≤ e ∧ e < lower d' r' w + w) : (d, r) = (d', r') := by
  have h := bound a.2
  exact ((owner_iff h d r).mp a).trans ((owner_iff h d' r').mp b).symm

theorem covers_iff :
    (∃ (d : Fin m) (r : Fin n), lower d r w ≤ e ∧ e < lower d r w + w) ↔
      e < m * n * w := by
  constructor
  · rintro ⟨d, r, _, hi⟩
    exact bound hi
  · intro h
    exact ⟨(owner h).1, (owner h).2, owner_hit h⟩

theorem empty (d : Fin m) (r : Fin n) (id : Nat) :
    ¬ (lower d r 0 ≤ id ∧ id < lower d r 0 + 0) := by
  omega

/-- For Q1 the last upper endpoint realizes the full expert count. -/
theorem all_ends_iff (width limit : Nat) :
    (∀ d : Fin 2, ∀ r : Fin 8, lower d r width + width < limit) ↔ width * 16 < limit := by
  constructor
  · intro h
    have last := h 1 7
    change 15 * width + width < limit at last
    omega
  · intro h d r
    apply Nat.lt_of_le_of_lt (end_le d r width)
    rw [Nat.mul_comm (2 * 8) width]
    exact h

theorem seed_lower (d : Fin 2) (r : Fin 8) :
    lower d r 4 = 32 * d.val + 4 * r.val := by
  unfold lower
  omega

end Q1.OccurrenceDelivery.Uniform
