import ChainPack
import ChainPublish

/-! Exact support of the ordinary 1584-byte transport record.
The offsets and little-endian decoder are those of Chain. No full-record
equality, zero padding, or extra memory access follows from decoding. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace EveningC.Fields
open CommVerify.DeepEP.Normal
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

theorem bounds (f : F) : (Chain.first f).val + 4 ≤ 1576 := by
  cases f <;> simp only [Chain.first] <;> omega

theorem aligned (f : F) : (Chain.first f).val % 4 = 0 := by
  cases f <;> simp only [Chain.first] <;> omega

def byte (f : F) (z : Fin 4) : Chain.ByteIx :=
  ⟨(Chain.first f).val + z.val, by have := bounds f; omega⟩

theorem useful (f : F) (z : Fin 4) : (byte f z).val < 1576 := by
  have := bounds f
  change (Chain.first f).val + z.val < 1576
  omega

theorem inside (f : F) (z : Fin 4) :
    (Chain.first f).val ≤ (byte f z).val ∧ (byte f z).val < (Chain.first f).val + 4 := by
  simp only [byte]
  omega

theorem sameFirst {f g : F} (h : (Chain.first f).val = (Chain.first g).val) : f = g := by
  cases f <;> cases g <;> simp [Chain.first,Fin.ext_iff] at h ⊢ <;> omega

theorem disjoint {f g : F} (ne : f ≠ g) :
    (Chain.first f).val + 4 ≤ (Chain.first g).val ∨
    (Chain.first g).val + 4 ≤ (Chain.first f).val := by
  have hf := aligned f
  have hg := aligned g
  have hn := mt (sameFirst (f := f) (g := g)) ne
  omega

theorem overlap {f g : F} {b : Chain.ByteIx}
    (hf : (Chain.first f).val ≤ b.val ∧ b.val < (Chain.first f).val + 4)
    (hg : (Chain.first g).val ≤ b.val ∧ b.val < (Chain.first g).val + 4) : f = g := by
  by_cases ne : f = g
  · exact ne
  have := disjoint ne
  omega

theorem injective {f g : F} {i j : Fin 4} (eq : byte f i = byte g j) :
    f = g ∧ i = j := by
  have same := inside f i
  rw [eq] at same
  have fg := overlap same (inside g j)
  subst g
  refine ⟨rfl, Fin.ext ?_⟩
  have h := congrArg Fin.val eq
  simp only [byte] at h
  exact Nat.add_left_cancel h

theorem covered (b : Chain.ByteIx) : (∃ f i, b = byte f i) ↔ b.val < 1576 := by
  constructor
  · rintro ⟨f,i,rfl⟩
    exact useful f i
  intro h
  let z : Fin 4 := ⟨b.val % 4, by omega⟩
  by_cases hx : b.val < 1536
  · refine ⟨.x ⟨b.val / 4,by omega⟩,z,Fin.ext ?_⟩
    change b.val = 4 * (b.val / 4) + b.val % 4
    omega
  by_cases hd : b.val < 1540
  · refine ⟨.domain,z,Fin.ext ?_⟩
    change b.val = 1536 + b.val % 4
    omega
  by_cases hm : b.val < 1544
  · refine ⟨.mask,z,Fin.ext ?_⟩
    change b.val = 1540 + b.val % 4
    omega
  by_cases hi : b.val < 1560
  · refine ⟨.idx ⟨(b.val - 1544) / 4, by omega⟩,z,Fin.ext ?_⟩
    change b.val = 1544 + 4 * ((b.val - 1544) / 4) + b.val % 4
    omega
  refine ⟨.weight ⟨(b.val - 1560) / 4, by omega⟩,z,Fin.ext ?_⟩
  change b.val = 1560 + 4 * ((b.val - 1560) / 4) + b.val % 4
  omega

theorem decode (row : Chain.Row) (f : F) :
    Nvl.decode (fun z => row (byte f z)) = Chain.unpack row f := by
  cases f <;> rfl

theorem fromBytes {row : Chain.Row} {f : F} {b : Fin 4 → Nat}
    (h : ∀ z, b z = row (byte f z)) : Nvl.decode b = Chain.unpack row f :=
  (congrArg Nvl.decode (funext h)).trans (decode row f)

theorem fixed {x y : Chain.Row} {f : F} (same : ∀ i, x (byte f i) = y (byte f i)) :
    Chain.unpack x f = Chain.unpack y f := (decode x f).symm.trans (fromBytes same)

theorem otherField {x y : Chain.Row} {f g : F} (ne : f ≠ g)
    (outside : ∀ b, (∀ i, b ≠ byte g i) → x b = y b) :
    Chain.unpack x f = Chain.unpack y f :=
  fixed (fun i => outside (byte f i) (fun _ eq => ne (injective eq).1))

theorem samePayload {x y : Chain.Row} (same : ∀ b : Chain.ByteIx, b.val < 1576 → x b = y b) :
    Chain.unpack x = Chain.unpack y :=
  funext fun f => fixed (fun z => same _ (useful f z))

theorem padding (s : D) (u : Nat → Nat) (a b : Chain.Row) :
    Chain.unpack (Chain.packed s u a) = Chain.unpack (Chain.packed s u b) :=
  samePayload fun i h => by simp only [Chain.packed,ite_eq_left h]

theorem padValue (s : D) (u : Nat → Nat) (a : Chain.Row) (b : Chain.ByteIx)
    (hi : 1576 ≤ b.val) : Chain.packed s u a b = a b :=
  ite_eq_right (Nat.not_lt_of_ge hi)

theorem hiddenByte (s : D) (u : Nat → Nat) (a : Chain.Row) (w : XWord) (z : Fin 4) :
    Chain.packed s u a (byte (.x w) z) = u (4 * w.val + z.val) := by
  have h : (byte (.x w) z).val < 1536 := by
    change 4 * w.val + z.val < 1536
    omega
  rw [Chain.packed,ite_eq_left (useful _ _),Nvl.Pack.wire]
  exact ite_eq_left h

#assert_proof_axioms useful
#assert_proof_axioms disjoint
#assert_proof_axioms overlap
#assert_proof_axioms injective
#assert_proof_axioms covered
#assert_proof_axioms fromBytes
#assert_proof_axioms otherField
#assert_proof_axioms padding
#assert_proof_axioms hiddenByte
#print axioms covered
#print axioms fromBytes
end EveningC.Fields
