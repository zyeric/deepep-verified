import ECFieldsCodec
import O1Bytes
import PackSigned

/-! Instantiate the byte support at the token of the supplied consumed row.
The mask check also works independently for skipped tokens. The computation
lemmas consume only the operands of the queried result. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace EveningC.Fields
open CommVerify.DeepEP.Normal hiding D Input Lane
open Q1.Progress Q1.Progress.Output
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}

def source (a : Direct.Bytes B d) (x : Direct.Row v d n) : Nat → Nat :=
  a.src x.item.source (x.item.key B).2

def packet (a : Direct.Bytes B d) (x : Direct.Row v d n) : Chain.Row :=
  Chain.packed x.item.source (source a x) (a.pad x.item.source (x.item.key B).2)

theorem sourceLegal (a : Direct.Bytes B d) (x : Direct.Row v d n) :
    Nvl.Pack.Legal false (source a x) := a.legal _ _ x.actual.eligible.1

theorem packetSized (a : Direct.Bytes B d) (x : Direct.Row v d n) :
    Sized (packet a x) := packSized _ _ (sourceLegal a x)

theorem packetWire (a : Direct.Bytes B d) (x : Direct.Row v d n) (f : F) :
    Chain.unpack (packet a x) f = a.wire x f := rfl

theorem decoded {a : Direct.Bytes B d} {x : Direct.Row v d n} {f : F} {b : Fin 4 → Nat}
    (h : ∀ z, b z = packet a x (byte f z)) : Nvl.decode b = a.wire x f :=
  fromBytes (row := packet a x) (f := f) h

theorem wireByte {a : Direct.Bytes B d} {x : Direct.Row v d n} {f : F} {y : Nat}
    (h : y = a.wire x f) (z : Fin 4) :
    Nvl.Pack.octet y z.val = packet a x (byte f z) := by
  rw [h]
  exact unpackByte (packetSized a x) f z

/-- Only the high 32-bit word of SourceMeta participates in the scan.
The caller supplies bytes from its real read, including on a miss. -/
theorem scan (a : Direct.Bytes B d) (s : S) (t : Nat) (lt : t < B.length s) (r : R)
    {b : Fin 4 → Nat}
    (read : ∀ z, b z = Chain.packed s (a.src s t) (a.pad s t) (byte .mask z)) :
    Nvl.decode b = (B.mask s d t).val ∧
    ((Nvl.decode b).testBit r.val = true ↔ a.src s t (1536 + r.val) = 1) ∧
    ((Nvl.decode b).testBit r.val = true ↔ wants B d r s t) ∧
    ((Nvl.decode b).testBit r.val = false ↔ ¬ wants B d r s t) := by
  have hw := fromBytes (row := Chain.packed s (a.src s t) (a.pad s t)) (f := .mask) read
  have legal := a.legal s t lt
  have eq := hw.trans ((Chain.Packed.masked _ _ _ legal).trans (a.matchesMask s t lt))
  refine ⟨eq,?_,?_,?_⟩
  · rw [hw]
    exact Chain.Packed.flags _ _ _ legal r
  · rw [eq]
    exact ⟨fun on => ⟨lt,on⟩, fun yes => yes.2⟩
  · rw [eq]
    simp only [wants,lt,true_and]
    cases (B.mask s d t).val.testBit r.val <;> decide

/-- Slot operations that supply a value to this result, directly or via
the X tile. Other real slot reads still incur lifetime obligations. -/
def operand (f : F) (u : Use) :=
  slotInput f u ∨ ∃ w, f = .x w ∧ u = .x w

theorem operandNeeds {f : F} {u : Use} (h : operand f u) : needs f u.field := by
  rcases h with h|⟨w,rfl,rfl⟩
  · exact slotNeeds h
  · exact .inl rfl

theorem fromOperands (a : Direct.Bytes B d) (x : Direct.Row v d n) {f : F}
    {slot : Use → Nat} {tile : XWord → Nat}
    (words : ∀ u, operand f u → slot u = a.wire x u.field)
    (viaTile : ∀ w, f = .x w → tile w = slot (.x w)) :
    Q.compute (a.input x.r) slot tile f = a.value x f := by
  refine Eq.trans ?_ (congrFun (a.compute x) f)
  apply locality
  · exact fun u h => words u (.inl h)
  · exact fun w eq => (viaTile w eq).trans (words (.x w) (.inr ⟨w,eq,rfl⟩))

theorem fromOperandBytes (a : Direct.Bytes B d) (x : Direct.Row v d n) {f : F}
    {slot : Use → Nat} {tile : XWord → Nat} {raw : Use → Fin 4 → Nat}
    (read : ∀ u, operand f u → ∀ z, raw u z = packet a x (byte u.field z))
    (load : ∀ u, operand f u → slot u = Nvl.decode (raw u))
    (viaTile : ∀ w, f = .x w → tile w = slot (.x w)) :
    Q.compute (a.input x.r) slot tile f = a.value x f :=
  fromOperands a x (fun u h => (load u h).trans (decoded (read u h))) viaTile

theorem passthrough (a : Direct.Bytes B d) (x : Direct.Row v d n) (f : F)
    (plain : ∀ k, f ≠ .idx k ∧ f ≠ .weight k) : a.value x f = a.wire x f := by
  cases f with
  | x w => exact (Chain.Packed.hidden x.item.source (source a x)
      (a.pad x.item.source (x.item.key B).2) w).symm
  | domain => exact (Chain.Packed.domain x.item.source (source a x)
      (a.pad x.item.source (x.item.key B).2)).symm
  | mask => exact (Chain.Packed.masked x.item.source (source a x)
      (a.pad x.item.source (x.item.key B).2) (sourceLegal a x)).symm
  | idx k => exact (absurd rfl (plain k).1)
  | weight k => exact (absurd rfl (plain k).2)

theorem topWire (a : Direct.Bytes B d) (x : Direct.Row v d n) (k : K) :
    a.wire x (.idx k) = source a x (1544+k.val) % 4294967296 ∧
    Nvl.Pack.widen (a.wire x (.idx k)) = source a x (1544+k.val) ∧
    a.wire x (.weight k) = source a x (1548+k.val) := by
  have legal := sourceLegal a x
  have idx : a.wire x (.idx k) = source a x (1544+k.val) % 4294967296 :=
    Chain.Packed.idx _ _ _ k
  refine ⟨idx,?_,Chain.Packed.weight _ _ _ legal k⟩
  rw [idx]
  exact Nvl.Pack.cast _ (legal.2.2 rfl k.val k.isLt).1

/-- This extra numeric bound is required only for the signed interpretation.
A retained FP32 weight is an unchanged bit string, with no arithmetic. -/
theorem signedTop (a : Direct.Bytes B d) (x : Direct.Row v d n) (k : K)
    (fit : a.lo x.r + a.experts x.r < 2147483648) :
    (Nvl.Pack.signed (a.value x (.idx k)), a.value x (.weight k)) =
    Nvl.Pack.spec (a.lo x.r) (a.experts x.r)
      (Nvl.Pack.signed (source a x (1544+k.val))) (source a x (1548+k.val)) :=
  Nvl.Pack.signedResult _ _ _ _ fit ((sourceLegal a x).2.2 rfl k.val k.isLt).1

#assert_proof_axioms packetSized
#assert_proof_axioms decoded
#assert_proof_axioms wireByte
#assert_proof_axioms scan
#assert_proof_axioms operandNeeds
#assert_proof_axioms fromOperandBytes
#assert_proof_axioms passthrough
#assert_proof_axioms topWire
#assert_proof_axioms signedTop
#print axioms fromOperandBytes
#print axioms signedTop
end EveningC.Fields
