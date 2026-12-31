import ODSpec
import ODUniform
import ODPartition

namespace Q1.OccurrenceDelivery

def uniformLayout (width : Nat) : Layout where
  lo z := Uniform.lower z.1 z.2 width
  width _ := width

variable {width e : Nat} {b : Batch}

theorem uniformFits_iff :
    Fits (uniformLayout width) ↔ width * 16 < 2147483648 := by
  rw [← Uniform.all_ends_iff]
  exact ⟨fun h d r => h (d, r), fun h z => h z.1 z.2⟩

theorem uniformRange_iff :
    (∃ z, Owns (uniformLayout width) z e) ↔ e < width * 16 := by
  rw [Nat.mul_comm width 16]
  change _ ↔ e < 2 * 8 * width
  rw [← Uniform.covers_iff (m := 2) (n := 8) (w := width) (e := e)]
  constructor
  · rintro ⟨z, h⟩
    exact ⟨z.1, z.2, h⟩
  · rintro ⟨d, r, h⟩
    exact ⟨(d, r), h⟩

theorem uniformBound (h : e < width * 16) : e < 2 * 8 * width := by
  rw [Nat.mul_comm width 16] at h
  exact h

theorem uniformOwns_iff (h : e < width * 16) (z : Dest) :
    Owns (uniformLayout width) z e ↔ z = Uniform.owner (uniformBound h) :=
  Uniform.owner_iff (uniformBound h) z.1 z.2

theorem uniformPartition (h : e < width * 16) :
    ∃ z, Owns (uniformLayout width) z e ∧
      ∀ y, Owns (uniformLayout width) y e → y = z :=
  ⟨Uniform.owner (uniformBound h), (uniformOwns_iff h _).mpr rfl,
    fun y => (uniformOwns_iff h y).mp⟩

theorem uniformRouting (ok : Legal b) (small : width * 16 < 2147483648)
    (range : ∀ p, InBatch b p → ∀ k, b.idx p k ≠ invalid → b.idx p k < width * 16) :
    Routing b (uniformLayout width) :=
  routing ok (uniformFits_iff.mpr small) fun p hp k hk => uniformPartition (range p hp k hk)

theorem uniformRouting_iff :
    Routing b (uniformLayout width) ↔
      Legal b ∧ width * 16 < 2147483648 ∧
      ∀ p, InBatch b p → ∀ k, b.idx p k ≠ invalid → b.idx p k < width * 16 := by
  constructor
  · intro h
    refine ⟨h.legal, uniformFits_iff.mp h.fits, ?_⟩
    intro p hp k hk
    exact uniformRange_iff.mp ⟨_, (h.exactOwner p hp k hk _).mpr rfl⟩
  · rintro ⟨ok, small, range⟩
    exact uniformRouting ok small range

theorem uniformZero_iff :
    Routing b (uniformLayout 0) ↔
      Legal b ∧ ∀ p, InBatch b p → ∀ k, b.idx p k = invalid := by
  rw [uniformRouting_iff]
  constructor
  · rintro ⟨ok, _, range⟩
    refine ⟨ok, ?_⟩
    intro p hp k
    by_cases hk : b.idx p k = invalid
    · exact hk
    · exact False.elim (Nat.not_lt_zero _ (range p hp k hk))
  · rintro ⟨ok, pad⟩
    exact ⟨ok, by decide, fun p hp k hk => False.elim (hk (pad p hp k))⟩

/-- The actual list search in the specification agrees with arithmetic
    on the full partition, independent of the particular input batch. -/
theorem uniformOwner (h : e < width * 16) :
    owner (uniformLayout width) e = Uniform.owner (uniformBound h) :=
  owner_of_unique ((uniformOwns_iff h (Uniform.owner (uniformBound h))).mpr rfl)
    (fun y => (uniformOwns_iff h y).mp)

theorem uniformOwner_values (h : e < width * 16) :
    (owner (uniformLayout width) e).1.val = e / width / 8 ∧
    (owner (uniformLayout width) e).2.val = e / width % 8 := by
  rw [uniformOwner h]
  exact ⟨rfl, rfl⟩

end Q1.OccurrenceDelivery
