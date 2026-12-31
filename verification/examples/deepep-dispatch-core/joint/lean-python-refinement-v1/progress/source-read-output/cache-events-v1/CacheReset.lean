import CacheFixture
namespace N9.Handoff.Cache.Fixed

-- The CUDA helper rounds the serialized size up to int4. The tensor
-- and scale layout is held fixed here. Offsets below are in bytes.
def stride (cached : Bool) := ((extent cached + 15) / 16) * 16
inductive Path | rdma | nvl deriving Repr, DecidableEq

def queues : Path → Nat | .rdma => 8 | .nvl => 16
def controls : Path → Nat | .rdma => 160 | .nvl => 96
def beginCtl (k : Path) (cached : Bool) := queues k * 4 * stride cached

-- One projection per physical buffer. Each source/destination pair
-- occupies a full ring even if it has no traffic.
def index (_k : Path) (cache : Bool) (i q b : Nat) :=
  (i*4 + q%4) * stride cache + b

def clear (k : Path) (cached : Bool) (mem : Nat → Nat) (offset : Nat) :=
  if beginCtl k cached ≤ offset ∧ offset < beginCtl k cached + 4*controls k then 0
  else mem offset

theorem shape (k : Path) (cached : Bool) (i q b : Nat) (live : i < queues k)
    (inside : b < extent cached) :
    index k cached i q b < beginCtl k cached := by
  cases k <;> cases cached <;> simp [extent,index,beginCtl,queues,stride] at * <;> omega

theorem cells (k : Path) (cached : Bool) (i j q v b t : Nat)
    (one : b < extent cached) (two : t < extent cached) :
    index k cached i q b = index k cached j v t ↔
      i = j ∧ q % 4 = v % 4 ∧ b = t := by
  cases k <;> cases cached <;> simp [extent,index,stride] at * <;> omega

theorem reset (k : Path) (mem : Nat → Nat) (b : Nat) (inside : b < 4*controls k) :
    clear k true mem (beginCtl k true + b) = 0 := by
  simp [clear,inside]

theorem missed (k : Path) (mem : Nat → Nat) :
    clear k false mem (beginCtl k true) = mem (beginCtl k true) := by
  cases k <;> simp [clear,beginCtl,stride,extent,queues]

theorem retained (k : Path) (mem : Nat → Nat) (i q b : Nat) (live : i < queues k)
    (inside : b < extent true) :
    clear k true mem (index k true i q b) = mem (index k true i q b) := by
  simp [clear,Nat.not_le_of_lt (shape _ _ _ _ _ live inside)]

-- With the previous dispatch and all consumers joined, arbitrary prior
-- images outside the zero range survive. No payload freshness follows.
theorem repeated (k : Path) (mem : Nat → Nat) : clear k true (clear k true mem) = clear k true mem := by
  funext i
  unfold clear
  split <;> simp_all

#assert_proof_axioms cells
#assert_proof_axioms reset
#assert_proof_axioms retained
end N9.Handoff.Cache.Fixed
