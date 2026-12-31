import CommVerify.Readers

namespace CommVerify.RingCredit

/-- The writer tests space against a possibly stale sample.  The caller binds
the sample, head and per-reader frontier to the same queue and epoch.
Natural subtraction alone is not a machine-word guard. -/
theorem retired {old next capacity observed head done : Nat}
    (earlier : old < next) (same : old % capacity = next % capacity)
    (room : next - observed < capacity) (authentic : observed ≤ head)
    (sound : head ≤ done) : old < done :=
  Nat.lt_of_lt_of_le (Readers.previousAtSlot_lt_credit earlier same room)
    (Nat.le_trans authentic sound)

/-- A reservation can exceed the final batch. Use the actual write ordinal. -/
theorem batchRoom {tail reserved observed capacity next : Nat}
    (positive : 0 < capacity) (space : tail + reserved ≤ observed + capacity)
    (inside : next < tail + reserved) : next - observed < capacity := by
  omega

/-- A pending set can be sparse. No assumption of consecutive consumption. -/
theorem notPending {old next capacity observed head stop : Nat} {pending : List Nat}
    (earlier : old < next) (same : old % capacity = next % capacity)
    (room : next - observed < capacity) (authentic : observed ≤ head)
    (sound : head ≤ Readers.beforePending stop pending) : old ∉ pending := by
  intro mem
  have past := retired earlier same room authentic sound
  exact Nat.not_lt_of_ge ((Readers.le_beforePending_iff.mp
    (Nat.le_refl (Readers.beforePending stop pending))).2 old mem) past

end CommVerify.RingCredit
