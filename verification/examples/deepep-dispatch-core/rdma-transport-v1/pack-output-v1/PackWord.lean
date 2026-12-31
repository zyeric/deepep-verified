import NvlOutput

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}


namespace Pack

def octet (v i : Nat) := (v / 256^i) % 256

theorem word (v : Nat) (h : v < 4294967296) :
    decode (fun i => octet v i.val) = v := by
  change v / 1 % 256 + 256 * (v / 256 % 256 + 256 * (v / 65536 % 256 +
    256 * (v / 16777216 % 256))) = v
  omega

-- Scalar cells for the int64 input and result. Only -1 and nonnegative
-- signed int32 IDs are admitted. Weights are arbitrary FP32 bit patterns.
def invalid := 18446744073709551615
def admissible (v : Nat) := v = invalid ∨ v < 2147483648
def widen (v : Nat) := if v < 2147483648 then v else v + 18446744069414584320
def localize (lo count id : Nat) :=
  if lo ≤ id ∧ id < lo + count then id - lo else invalid
def filterWeight (id bits : Nat) := if id = invalid then 0 else bits

theorem cast (v : Nat) (h : admissible v) : widen (v % 4294967296) = v := by
  unfold admissible invalid at h
  unfold widen
  split <;> omega

def limit (cache : Bool) := if cache then 1544 else 1552
def Legal (cache : Bool) (u : Nat → Nat) : Prop :=
  (∀ b, b < 1536 → u b < 256) ∧ (∀ i, i < 8 → u (1536+i) ≤ 1) ∧
  (cache = false → ∀ k, k < 4 → admissible (u (1544+k)) ∧ u (1548+k) < 4294967296)

def mask (u : Nat → Nat) :=
  u 1536 + 2*u 1537 + 4*u 1538 + 8*u 1539 + 16*u 1540 + 32*u 1541 + 64*u 1542 + 128*u 1543

theorem flags {cache : Bool} {u : Nat → Nat} (h : Legal cache u) :
    mask u < 256 ∧ ∀ r : Fin 8, (mask u).testBit r.val = true ↔ u (1536+r.val) = 1 := by
  have a : u 1536 ≤ 1 := h.2.1 0 (by decide)
  have b : u 1537 ≤ 1 := h.2.1 1 (by decide)
  have c : u 1538 ≤ 1 := h.2.1 2 (by decide)
  have d : u 1539 ≤ 1 := h.2.1 3 (by decide)
  have f : u 1540 ≤ 1 := h.2.1 4 (by decide)
  have g : u 1541 ≤ 1 := h.2.1 5 (by decide)
  have j : u 1542 ≤ 1 := h.2.1 6 (by decide)
  have k : u 1543 ≤ 1 := h.2.1 7 (by decide)
  unfold mask
  refine ⟨by omega,fun ⟨r,hr⟩ => ?_⟩
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
  rcases this with h|h|h|h|h|h|h|h <;> subst r <;> simp <;> omega

def wire (s : Fin 2) (u : Nat → Nat) (b : Nat) :=
  if b < 1536 then u b
  else if b < 1540 then octet s.val (b-1536)
  else if b < 1544 then octet (mask u) (b-1540)
  else octet (u (1544 + (b-1544)/4) % 4294967296) ((b-1544)%4)

def top (k i : Fin 4) (weight : Bool) : Fin (Device.fields false) :=
  ⟨(if weight then 1560 else 1544)+4*k.val+i.val, by change _ < 1576; split <;> omega⟩

private theorem eqOct {u : Nat → Nat} {a b i j : Nat} (h : a = b) (g : i = j) :
    octet (u a % 4294967296) i = octet (u b % 4294967296) j := by rw [h,g]

theorem topWord (s : Fin 2) (u : Nat → Nat) (k : Fin 4) (w : Bool) :
    decode (fun i => wire s u (top k i w).val) =
      u ((if w then 1548 else 1544)+k.val) % 4294967296 := by
  rw [← word _ (Nat.mod_lt _ (by decide : 0 < 4294967296))]
  apply congrArg decode
  funext i
  unfold wire top
  cases w <;> simp only [Bool.false_eq_true,↓reduceIte]
  all_goals
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    apply eqOct <;> omega

theorem alignment (h s : Nat) : (16*h+4*s)%8 = 0 ↔ s%2 = 0 := by omega
#assert_proof_axioms alignment
#assert_proof_axioms flags
#assert_proof_axioms topWord
#assert_proof_axioms cast
end Pack

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
