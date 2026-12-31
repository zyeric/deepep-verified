import ODLayoutFlat

/-!
The physical tensor view before any Q1 masks, intervals, channels or
candidate execution are supplied. Elements are bit patterns. The ID
precondition is on the signed int64 value in each *live* position.
-/
namespace Q1.OccurrenceDelivery.LayoutSource.Tensor

structure Arrays where
  length : Src → Nat
  hidden : Src → Nat → BitVec 8
  id : Src → Nat → BitVec 64
  weight : Src → Nat → BitVec 32

def Valid (E : Nat) (x : BitVec 64) : Prop :=
  x.toInt = -1 ∨ 0 ≤ x.toInt ∧ x.toInt < E

def Domain (a : Arrays) (E : Nat) : Prop :=
  ∀ s t, t < a.length s → ∀ k : Pos, Valid E (a.id s (t*4+k.val))

def raw (a : Arrays) : Flat.Raw := fun s i => (a.id s i).toNat

def batch (a : Arrays) : Batch where
  length := a.length
  idx p k := raw a p.1 (p.2*4+k.val)
  weightBits p k := (a.weight p.1 (p.2*4+k.val)).toNat

def data (a : Arrays) (s : Src) (t j : Nat) : Nat :=
  if j < 1536 then (a.hidden s (t*1536+j)).toNat
  else if 1544 ≤ j ∧ j < 1548 then raw a s (t*4+(j-1544))
  else if 1548 ≤ j ∧ j < 1552 then (a.weight s (t*4+(j-1548))).toNat
  else 0

theorem low_word (x : BitVec 64) :
    castID x.toNat = (BitVec.ofNat 32 x.toNat).toInt := by
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_ofNat]
  let n := x.toNat % 4294967296
  change (if n < 2147483648 then (n : Int) else (n : Int) - 4294967296) =
    (if 2*n < 4294967296 then (n : Int) else (n : Int) - 4294967296)
  by_cases h : n < 2147483648
  · rw [ite_eq_left h,ite_eq_left (by omega)]
  · rw [ite_eq_right h,ite_eq_right (by omega)]

theorem signed_range {E : Nat} (cap : E ≤ 2147483648) (x : BitVec 64) :
    Valid E x ↔ x.toNat = invalid ∨ x.toNat < E := by
  have size : x.toNat < 18446744073709551616 := x.isLt
  unfold Valid invalid
  simp only [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem signed_cast {E : Nat} {x : BitVec 64} (cap : E ≤ 2147483648) (ok : Valid E x) :
    castID x.toNat = x.toInt ∧ (BitVec.ofNat 32 x.toNat).toInt = x.toInt ∧
    (x.toNat = invalid ↔ x.toInt = -1) := by
  have cond := (signed_range cap x).mp ok
  have good : castID x.toNat = x.toInt := by
    rcases cond with none | live
    · rw [none,cast_invalid,BitVec.toInt_eq_toNat_cond,none]
      decide
    · rw [cast_valid (by omega),BitVec.toInt_eq_toNat_of_lt (by omega)]
  refine ⟨good,(low_word x).symm.trans good,?_⟩
  rw [← good]
  rcases cond with none | live
  · rw [none,cast_invalid]; simp
  · rw [cast_valid (by omega)]
    unfold invalid
    omega

theorem same (a : Arrays) : Flat.Same (batch a) (raw a) := fun _ _ _ _ => rfl

theorem legal {a : Arrays} {E : Nat} (cap : E ≤ 2147483648) (ok : Domain a E) :
    Legal (batch a) := by
  intro p live k
  have cell := (signed_range cap _).mp (ok p.1 p.2 live k)
  exact ⟨cell.imp_right (fun h => Nat.lt_of_lt_of_le h cap),(a.weight _ _).isLt⟩

theorem in_range {a : Arrays} {E : Nat} (cap : E ≤ 2147483648) (ok : Domain a E)
    (s : Src) (t : Nat) (live : t < a.length s) (k : Pos)
    (valid : raw a s (t*4+k.val) ≠ invalid) : raw a s (t*4+k.val) < E :=
  ((signed_range cap _).mp (ok s t live k)).resolve_left valid

theorem hidden_eq (a : Arrays) (s : Src) (t j : Nat) (h : j < 1536) :
    data a s t j = (a.hidden s (t*1536+j)).toNat := by rw [data,ite_eq_left h]

theorem id_eq (a : Arrays) (s : Src) (t : Nat) (k : Pos) :
    data a s t (1544+k.val) = (batch a).idx (s,t) k := by
  rw [data,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  rfl

theorem weight_eq (a : Arrays) (s : Src) (t : Nat) (k : Pos) :
    data a s t (1548+k.val) = (batch a).weightBits (s,t) k := by
  rw [data,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  rfl

theorem aliases :
    castID (BitVec.ofInt 64 (-4294967296)).toNat = 0 ∧
    ¬ Valid 64 (BitVec.ofInt 64 (-4294967296)) ∧
    castID (BitVec.ofInt 64 4294967295).toNat = -1 ∧
    ¬ Valid 64 (BitVec.ofInt 64 4294967295) ∧
    Valid 64 (BitVec.ofInt 64 (-1)) := by
  unfold Valid
  decide +kernel

#print axioms low_word
#print axioms signed_range
#print axioms signed_cast
#print axioms same
#print axioms legal
#print axioms in_range
#print axioms hidden_eq
#print axioms id_eq
#print axioms weight_eq
#print axioms aliases
end Q1.OccurrenceDelivery.LayoutSource.Tensor
