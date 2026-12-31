import ODByteView

/-!
Saved head tables use two different row-major layouts. Typed int32
entries are read little-endian, with the sign retained. The two offsets
in the forwarder come from distinct signed-int expressions.
-/
namespace Q1.OccurrenceDelivery.HeadGrid
open ByteView (Byte le32 le32_lt)
set_option maxHeartbeats 1400000

def word (bytes : Nat → Byte) (off : Nat) : Int :=
  let u := le32 bytes off
  if u < 2147483648 then u else (u : Int) - 4294967296

def select (x : Int) : Option Nat := if x < 0 then none else some x.toNat

theorem signedRange (bytes : Nat → Byte) (off : Nat) :
    -2147483648 ≤ word bytes off ∧ word bytes off < 2147483648 := by
  have hx := le32_lt bytes off
  dsimp only [word]
  split <;> omega

theorem select_iff (bytes : Nat → Byte) (off q : Nat) :
    select (word bytes off) = some q ↔ le32 bytes off = q ∧ q < 2147483648 := by
  have hx := le32_lt bytes off
  by_cases h : le32 bytes off < 2147483648
  · have nonneg : ¬ (le32 bytes off : Int) < 0 := by omega
    simp only [select,word,ite_eq_left h,ite_eq_right nonneg,Int.toNat_natCast,
      Option.some.injEq]
    omega
  · have neg : (le32 bytes off : Int) - 4294967296 < 0 := by omega
    simp only [select,word,ite_eq_right h,ite_eq_left neg,reduceCtorEq,false_iff]
    omega

def senderOffset (d : Fin 2) (first t : Nat) := 4*((first+t)*2+d.val)

def readerOffset (r : Fin 8) (base q : Nat) := 4*((base*8+r.val)+q*8)

theorem senderLimits {first t rows : Nat} (d : Fin 2)
    (cell : first + t < rows) (size : rows < 2147483648) :
    (first+t)*2+d.val < 9223372036854775808 ∧ senderOffset d first t + 4 ≤ 8*rows := by
  unfold senderOffset
  omega

theorem readerShape (r : Fin 8) (base q : Nat) :
    readerOffset r base q = 4*((base+q)*8+r.val) := by
  unfold readerOffset
  omega

theorem readerLimits {base q rows : Nat} (r : Fin 8) (cell : base+q < rows) :
    readerOffset r base q + 4 ≤ 32*rows ∧
      (base*8+r.val < 2147483648 ∧ q*8 < 2147483648 ↔
        base < 268435456 ∧ q < 268435456) := by
  rw [readerShape]
  omega

/-- A one-past pointer to the empty last interval is special. Even if
no record is loaded, the initial shifted pointer must be considered. -/
theorem emptyShift (r : Fin 8) (rows : Nat) : rows*8+r.val ≤ rows*8 ↔ r = 0 := by
  constructor
  · intro h
    exact Fin.ext (show r.val = 0 by omega)
  · rintro rfl
    simp

def column (bytes : Nat → Byte) (offset : Nat → Nat) (n : Nat) : List Int :=
  (List.range n).map fun i => word bytes (offset i)

theorem column_eq {i n : Nat} (inside : i < n) (bytes : Nat → Byte) (offset : Nat → Nat) :
    (column bytes offset n)[i]? = some (word bytes (offset i)) := by
  simp [column,inside]

end Q1.OccurrenceDelivery.HeadGrid
