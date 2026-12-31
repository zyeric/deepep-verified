import ODLayoutFold

/-!
One row of is_token_in_rank followed by the eight SourceMeta bits.
The increment scan depends only on the four ID words and rank geometry.
The metadata loop starts at zero and includes the shift by zero.
-/
namespace Q1.OccurrenceDelivery.LayoutSource
open RankBlocks

abbrev Flags := Fin 8 → Bool

def flag (d : Fin 2) (w : Nat) (ids : Pos → Nat) : Flags :=
  fun r => decide (0 < rankCount d w ids r)

def insertFlag (f : Flags) (acc : Nat) (r : Fin 8) : Nat :=
  acc ||| (if f r then 2 ^ r.val else 0)

theorem pack_bound (f : Flags) (rs : List (Fin 8)) (a : Nat) (ha : a < 2^8) :
    rs.foldl (insertFlag f) a < 2^8 := by
  induction rs generalizing a with
  | nil => exact ha
  | cons r rs ih =>
    rw [List.foldl_cons]
    apply ih
    apply Nat.or_lt_two_pow ha
    split
    · exact Nat.pow_lt_pow_right (by decide) r.isLt
    · decide

theorem pack_value (f : Flags) (rs : List (Fin 8)) (a : Nat) (r : Fin 8) :
    (rs.foldl (insertFlag f) a).testBit r.val = true ↔
      a.testBit r.val = true ∨ (r ∈ rs ∧ f r = true) := by
  induction rs generalizing a with
  | nil => simp
  | cons j rs ih =>
    rw [List.foldl_cons,ih]
    by_cases eq : r = j
    · subst j
      cases bit : f r <;> simp [insertFlag,bit]
    · have ne : j.val ≠ r.val := fun h => eq (Fin.ext h.symm)
      cases bit : f j
      · simp [insertFlag,bit,eq]
      · simp [insertFlag,bit,ne,eq]

def pack (f : Flags) : Fin 256 :=
  ⟨(List.finRange 8).foldl (insertFlag f) 0,pack_bound f _ 0 (by decide)⟩

theorem packed_bit (f : Flags) (r : Fin 8) :
    (pack f).val.testBit r.val = f r := by
  apply Bool.eq_iff_iff.mpr
  simp [pack,pack_value,List.mem_finRange]

def mask (d : Fin 2) (w : Nat) (ids : Pos → Nat) : Fin 256 :=
  pack (flag d w ids)

theorem mask_count (d : Fin 2) (w : Nat) (ids : Pos → Nat) (r : Fin 8) :
    (mask d w ids).val.testBit r.val = true ↔ 0 < rankCount d w ids r := by
  rw [mask,packed_bit,flag,decide_eq_true_eq]

theorem mask_domain (d : Fin 2) (w : Nat) (ids : Pos → Nat) :
    0 < domainCount d w ids ↔ ∃ r : Fin 8, (mask d w ids).val.testBit r.val = true := by
  simp only [domain_iff,mask_count]

theorem mask_chosen {b : Batch} {p : Tok} {w : Nat} (ok : Legal b)
    (hp : InBatch b p) (positive : 0 < w) (small : w * 16 < 2147483648) (z : Dest) :
    (mask z.1 w (b.idx p)).val.testBit z.2.val = true ↔ Chosen b (uniformLayout w) z p := by
  rw [mask_count,count_slots ok hp small z,count_iff positive]
  exact ⟨fun h => ⟨hp,h⟩,And.right⟩

#print axioms pack_bound
#print axioms pack_value
#print axioms packed_bit
#print axioms mask_count
#print axioms mask_domain
#print axioms mask_chosen
end Q1.OccurrenceDelivery.LayoutSource
