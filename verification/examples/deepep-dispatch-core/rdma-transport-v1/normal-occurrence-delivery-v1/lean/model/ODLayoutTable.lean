import ODLayoutMask

/-!
Eight one-byte booleans in a row of the layout table are loaded as
a little-endian uint64 and then viewed as booleans for SourceMeta.
The packed rank mask is a different, eight-bit quantity. These are
value-level operations under a fixed byte representation and visibility.
-/
namespace Q1.OccurrenceDelivery.LayoutSource.Table

def bytes (f : Flags) (rs : List (Fin 8)) : Nat :=
  rs.foldr (fun r acc => (if f r then 2 ^ (8*r.val) else 0) ||| acc) 0

theorem bytes_bound (f : Flags) (rs : List (Fin 8)) : bytes f rs < 2^64 := by
  induction rs with
  | nil => exact Nat.two_pow_pos _
  | cons r rs ih =>
    change ((if f r then 2 ^ (8*r.val) else 0) ||| bytes f rs) < 2^64
    apply Nat.or_lt_two_pow _ ih
    split
    · exact Nat.pow_lt_pow_right (by decide) (by omega)
    · exact Nat.two_pow_pos _

theorem bytes_bit (f : Flags) (rs : List (Fin 8)) (i : Nat) :
    (bytes f rs).testBit i = true ↔ ∃ r ∈ rs, f r = true ∧ 8*r.val = i := by
  induction rs with
  | nil => simp [bytes]
  | cons r rs ih =>
    change ((if f r then 2 ^ (8*r.val) else 0) ||| bytes f rs).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    cases f r <;> simp [Nat.testBit_two_pow]

def load (f : Flags) : Fin (2^64) :=
  ⟨bytes f (List.finRange 8),bytes_bound f _⟩

def byte (x : Fin (2^64)) (r : Fin 8) : Nat := x.val / 2^(8*r.val) % 2^8

theorem load_bit (f : Flags) (i : Nat) :
    (load f).val.testBit i = true ↔ ∃ r, f r = true ∧ 8*r.val = i := by
  simp only [load,bytes_bit,List.mem_finRange,true_and]

theorem byte_value (f : Flags) (r : Fin 8) :
    byte (load f) r = if f r then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [byte,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    Bool.and_eq_true,decide_eq_true_eq,load_bit]
  constructor
  · rintro ⟨small,j,on,eq⟩
    have same : j = r := Fin.ext (by omega)
    have zero : i = 0 := by omega
    subst j
    rw [ite_eq_left on,Nat.testBit_one_eq_true_iff_self_eq_zero]
    exact zero
  · cases on : f r
    · simp
    · intro h
      have zero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
      exact ⟨by omega,r,on,by omega⟩

def view (x : Fin (2^64)) : Flags := fun r => decide (byte x r ≠ 0)

theorem view_load (f : Flags) : view (load f) = f := by
  funext r
  cases bit : f r <;> simp [view,byte_value,bit]

theorem load_nonzero (f : Flags) : (load f).val ≠ 0 ↔ ∃ r, f r = true := by
  constructor
  · intro nz
    obtain ⟨i,bit⟩ := Nat.exists_testBit_of_ne_zero nz
    obtain ⟨r,yes,_⟩ := (load_bit f i).mp bit
    exact ⟨r,yes⟩
  · rintro ⟨r,yes⟩ z
    have bit := (load_bit f (8*r.val)).mpr ⟨r,yes,rfl⟩
    simp [z] at bit

theorem pack_nonzero (f : Flags) : (pack f).val ≠ 0 ↔ ∃ r, f r = true := by
  constructor
  · intro nz
    obtain ⟨i,bit⟩ := Nat.exists_testBit_of_ne_zero nz
    have bound : i < 8 := by
      by_cases h : i < 8
      · exact h
      · have lt := Nat.lt_of_lt_of_le (show (pack f).val < 2^8 from (pack f).isLt)
          (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt h))
        rw [Nat.testBit_lt_two_pow lt] at bit
        contradiction
    exact ⟨⟨i,bound⟩,(packed_bit f _).symm.trans bit⟩
  · rintro ⟨r,yes⟩ z
    have bit := (packed_bit f r).trans yes
    simp [z] at bit

def encodeMeta (x : Fin (2^64)) : Fin 256 := pack (view x)

theorem meta_load (d : Fin 2) (w : Nat) (ids : Pos → Nat) :
    encodeMeta (load (flag d w ids)) = mask d w ids := by rw [encodeMeta,view_load]; rfl

theorem skip_test (d : Fin 2) (w : Nat) (ids : Pos → Nat) :
    ((load (flag d w ids)).val ≠ 0 ↔ (mask d w ids).val ≠ 0) ∧
      ((load (flag d w ids)).val ≠ 0 ↔ 0 < domainCount d w ids) := by
  refine ⟨(load_nonzero _).trans (pack_nonzero _).symm,?_⟩
  simp only [load_nonzero,flag,decide_eq_true_eq,domain_iff]

/-- The source assigns slot zero, then runs the OR loop from one. -/
def initialized (f : Flags) : Nat :=
  (List.finRange 8).tail.foldl (insertFlag f) (f 0).toNat

theorem initialized_eq (f : Flags) : initialized f = (pack f).val := by
  have head : insertFlag f 0 0 = (f 0).toNat := by
    cases bit : f 0 <;> simp [insertFlag,bit]
  change initialized f = (List.finRange 8).foldl (insertFlag f) 0
  rw [show List.finRange 8 = (0 : Fin 8) :: (List.finRange 8).tail by decide,
    List.foldl_cons,head]
  rfl

theorem source_word (d : Fin 2) (w : Nat) (ids : Pos → Nat) :
    initialized (view (load (flag d w ids))) = (mask d w ids).val := by
  rw [view_load,initialized_eq]
  rfl

theorem different_units :
    (load (fun r => r == 1)).val = 256 ∧ initialized (fun r => r == 1) = 2 := by
  decide +kernel

#print axioms initialized_eq
#print axioms source_word
#print axioms different_units
#print axioms bytes_bound
#print axioms bytes_bit
#print axioms byte_value
#print axioms view_load
#print axioms load_nonzero
#print axioms pack_nonzero
#print axioms meta_load
#print axioms skip_test
end Q1.OccurrenceDelivery.LayoutSource.Table
