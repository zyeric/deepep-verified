import ODSpec

/-!
A receiver-side observation is a tensor-relative address and the bits
returned by one load. Neither a source key nor a position is an input
to the decoder. The caller supplies the allocation identity, the event's
address within that allocation, and its read value. Absence of aliasing
between different live allocations is an implementation obligation.
-/
namespace Q1.OccurrenceDelivery.ByteView

inductive Tensor where
  | hidden | header | idx | weight
  deriving DecidableEq, Repr

structure Address where
  dst : Dest
  tensor : Tensor
  offset : Nat
  deriving DecidableEq, Repr

structure Load where
  addr : Address
  word : Nat
  deriving DecidableEq, Repr

def idxAt (z : Dest) (j : Nat) (i : Pos) : Address := ⟨z,.idx,32*j + 8*i.val⟩
def wtAt (z : Dest) (j : Nat) (i : Pos) : Address := ⟨z,.weight,16*j + 4*i.val⟩
def srcAt (z : Dest) (j : Nat) : Address := ⟨z,.header,8*j⟩
def maskAt (z : Dest) (j : Nat) : Address := ⟨z,.header,8*j+4⟩
def xAt (z : Dest) (j : Nat) (i : Fin 1536) : Address := ⟨z,.hidden,1536*j+i.val⟩

def signed64 (w : Nat) : Int :=
  if w < 9223372036854775808 then w else (w : Int) - 18446744073709551616

def position (offset : Nat) : Pos := ⟨offset / 8 % 4, Nat.mod_lt _ (by decide)⟩

/-- The native row number is local to the destination. It is not an
absolute input token, a ring slot or a flattened list index. -/
abbrev Cell := Dest × Nat × Pos × Int × Nat

def decode (a b : Load) : Option Cell :=
  let z := a.addr.dst
  let j := a.addr.offset / 32
  let i := position a.addr.offset
  if a.addr = idxAt z j i ∧ b.addr = wtAt z j i ∧
      a.word < 18446744073709551616 ∧ b.word < 4294967296 then
    some (z,j,i,signed64 a.word,b.word)
  else none

theorem index_inverse (z : Dest) (j : Nat) (i : Pos) :
    (idxAt z j i).offset / 32 = j ∧ position (idxAt z j i).offset = i := by
  constructor
  · simp only [idxAt]
    omega
  · apply Fin.ext
    simp only [idxAt,position]
    omega

theorem weight_inverse (z : Dest) (j : Nat) (i : Pos) :
    (wtAt z j i).offset / 16 = j ∧ (wtAt z j i).offset / 4 % 4 = i.val := by
  simp only [wtAt]
  omega

/-- Exact acceptance, including rejection of cross-row or cross-lane
reads, misalignment, wrong tensors or readers, and over-wide words. -/
theorem decode_iff (a b : Load) (z : Dest) (j : Nat) (i : Pos) (e : Int) (w : Nat) :
    decode a b = some (z,j,i,e,w) ↔
      a.addr = idxAt z j i ∧ b.addr = wtAt z j i ∧
      a.word < 18446744073709551616 ∧ b.word < 4294967296 ∧
      signed64 a.word = e ∧ b.word = w := by
  constructor
  · intro h
    unfold decode at h
    dsimp only at h
    split at h
    · rename_i ok
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
      exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,rfl,rfl⟩
    · contradiction
  · rintro ⟨ha,hb,ia,wb,rfl,rfl⟩
    have row := (index_inverse z j i).1
    have lane := (index_inverse z j i).2
    have dst : a.addr.dst = z := congrArg Address.dst ha
    unfold decode
    dsimp only
    rw [dst,ha,row,lane,ite_eq_left ⟨rfl,hb,ia,wb⟩]

/-- Interpretation of eight or four contiguous returned bytes. Little
endian here is an explicit representation choice for byte logs. -/
abbrev Byte := Fin 256

def le32 (bytes : Nat → Byte) (atByte : Nat) : Nat :=
  (bytes atByte).val + 256 * (bytes (atByte+1)).val +
    65536 * (bytes (atByte+2)).val + 16777216 * (bytes (atByte+3)).val

def le64 (bytes : Nat → Byte) (atByte : Nat) : Nat :=
  le32 bytes atByte + 4294967296 * le32 bytes (atByte+4)

theorem le32_lt (bytes : Nat → Byte) (off : Nat) : le32 bytes off < 4294967296 := by
  unfold le32
  omega

theorem le64_lt (bytes : Nat → Byte) (off : Nat) :
    le64 bytes off < 18446744073709551616 := by
  have := le32_lt bytes off
  have := le32_lt bytes (off+4)
  unfold le64
  omega

/-- The two byte logs are separate. Only the bytes at the two selected
offsets affect the result. -/
theorem decode_bytes (z : Dest) (j : Nat) (i : Pos) (indices weights : Nat → Byte) :
    let a := idxAt z j i
    let b := wtAt z j i
    decode ⟨a,le64 indices a.offset⟩ ⟨b,le32 weights b.offset⟩ =
      some (z,j,i,signed64 (le64 indices a.offset),le32 weights b.offset) := by
  exact (decode_iff ..).mpr ⟨rfl,rfl,le64_lt _ _,le32_lt _ _,rfl,rfl⟩


end Q1.OccurrenceDelivery.ByteView
