import SiteData

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Image.Payload
open CommVerify.EventGraph Prehead

open CommVerify.ProxySnapshot Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled
set_option maxRecDepth 4096

-- X is viewed as subwords of int4. The ID load is a 64-bit scalar.
inductive Field where
  | x (b : Fin 384)
  | idx (k : Fin 4)

def use : Field → Use
  | .x b => .x b
  | .idx k => .idx k

def pos (f : Field) (i : Fin 4) := 4 * (use f).col.val + i.val

theorem within (f : Field) (i : Fin 4) : pos f i < 1584 := by
  unfold pos
  omega

theorem disjoint (f g : Field) (i j : Fin 4) (eq : pos f i = pos g j) :
    f = g ∧ i = j := by
  cases f <;> cases g <;> simp [pos,use,Use.col] at * <;> omega

-- The reverse direction rules out a silently omitted subword.
theorem covered (b : Nat) :
    (b < 1536 ∨ 1544 ≤ b ∧ b < 1560) ↔ ∃ f i, pos f i = b := by
  constructor
  · rintro (h|h)
    · refine ⟨.x ⟨b / 4,by omega⟩,⟨b % 4,by omega⟩,?_⟩
      simp only [pos,use,Use.col]
      omega
    · refine ⟨.idx ⟨(b-1544)/4,by omega⟩,⟨b%4,by omega⟩,?_⟩
      simp only [pos,use,Use.col]
      omega
  · rintro ⟨f,i,rfl⟩
    cases f <;> simp only [pos,use,Use.col] <;> omega

def index (f : Field) (i : Fin 4) : Fin (Device.width false) := ⟨pos f i,within f i⟩

-- Distinct input allocations (false for X, true for ID).
def array : Field → Bool
  | .x _ => false
  | .idx _ => true

def offset (q : Nat) : Field → Nat
  | .x b => 1536*q + 4*b.val
  | .idx k => 32*q + 8*k.val

theorem inputUnique {q t : Nat} {f g : Field} (a : array f = array g)
    (h : offset q f = offset t g) : q = t ∧ f = g := by
  cases f <;> cases g <;> simp [array,offset] at * <;> omega

def lane (s : Fin 2) (q : Nat) : Field → Nat
  | .x b => (b.val/4)%32
  | .idx k => Origin.packLane s q k

-- N = 96 int4, unroll = 5. Only tail iterations 0,1,2 execute.
theorem xSite (s : Fin 2) (q : Nat) (b : Fin 384) (i : Fin 4) :
    let l := lane s q (.x b)
    let n := b.val/128
    let d := b.val%4
    l < 32 ∧ n < 3 ∧ l + 32*n < 96 ∧
    offset q (.x b) = 16 * (96*q + l + 32*n) + 4*d ∧
    pos (.x b) i = 16 * (l + 32*n) + 4*d + i.val ∧
    ∀ a t v, a < 32 → v < 4 → 4*(a+32*t)+v = b.val → a = l ∧ t = n ∧ v = d := by
  simp only [lane,offset,pos,use,Use.col]
  refine ⟨by omega,by omega,by omega,by omega,by omega,fun _ _ _ _ _ _ => by omega⟩

theorem idSite (s : Fin 2) (q : Nat) (k i : Fin 4) :
    let l := lane s q (.idx k)
    l < 32 ∧ l / 4 = Origin.earlier s q ∧ l % 4 = k.val ∧
    offset q (.idx k) = 8 * (4*q + l%4) ∧
    pos (.idx k) i = 1544 + 4*(l%4) + i.val := by
  simp only [lane,offset,pos,use,Use.col,Origin.packLane,Origin.earlier]
  split <;> omega

abbrev Input := Fin 2 → Nat → Fin 384 → Nat

def raw (v : Input) (s : Fin 2) (q : Nat) : Field → Nat
  | .x b => v s q b
  | .idx k => (src s q k).1

def narrow : Field → Nat → Nat
  | .x _, w => w
  | .idx _, w => w % 4294967296

-- Local register operations before the wire projection. The X source
-- is one 32-bit component of an int4. idx drops the high 32 bits.
def packedBits : Field → Nat → BitVec 32
  | .x _, w => BitVec.ofNat 32 w
  | .idx _, w => (BitVec.ofNat 64 w).setWidth 32

theorem toWire (v : Input) (s : Fin 2) (q : Nat) (f : Field)
    (bits : ∀ b, v s q b < 4294967296) :
    (packedBits f (raw v s q f)).toNat = narrow f (raw v s q f) := by
  cases f with
  | x b => exact Nat.mod_eq_of_lt (bits b)
  | idx k =>
    simp only [packedBits,BitVec.toNat_setWidth,BitVec.toNat_ofNat,narrow]
    exact Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)

theorem fromWire (v : Nat) (h : v < 4294967296) :
    ((BitVec.ofNat 32 v).signExtend 64).toNat = Pack.widen v := by
  simp only [BitVec.toNat_signExtend,BitVec.toNat_setWidth,BitVec.msb_eq_decide,
    BitVec.toNat_ofNat,decide_eq_true_eq,Pack.widen]
  change v % 4294967296 % 18446744073709551616 +
    (if 2147483648 ≤ v % 4294967296 then 18446744069414584320 else 0) = _
  split <;> split <;> omega

set_option maxHeartbeats 4000000 in
theorem signed : ∀ s, ∀ q : Fin 64, ∀ k,
    (src s q.val k).1 = Pack.invalid ∨ (src s q.val k).1 < 2147483648 := by decide +kernel

#assert_proof_axioms covered
#assert_proof_axioms disjoint
#assert_proof_axioms inputUnique
#assert_proof_axioms xSite
#assert_proof_axioms idSite
#assert_proof_axioms toWire
#assert_proof_axioms fromWire
#assert_proof_axioms signed

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Image.Payload
