import TraceData

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Origin
open CommVerify.EventGraph Prehead

-- One source token per ticket in channel zero, K = 4. The preceding
-- target, domain zero, is present except at the two empty mask entries.
def earlier (s : Fin 2) (q : Nat) :=
  if (q+s.val)%8 = 0 ∨ (q+s.val)%8 = 6 then 0 else 1

def packLane (s : Fin 2) (q : Nat) (k : Fin 4) := earlier s q * 4 + k.val
def inputOffset (q : Nat) (k : Fin 4) := 16*q + 4*k.val
def weight (k i : Fin 4) := 1560 + 4*k.val + i.val

theorem packSite (s : Fin 2) (q : Nat) (k i : Fin 4) :
    packLane s q k < 4 * (earlier s q + 1) ∧
    packLane s q k + 32 ≥ 4 * (earlier s q + 1) ∧
    packLane s q k / 4 = earlier s q ∧ packLane s q k % 4 = k.val ∧
    inputOffset q k = 4 * (4*q + packLane s q k % 4) ∧
    1536 + 8 + 4 * (4 + packLane s q k % 4) + i.val = weight k i ∧
    1560 ≤ weight k i ∧ weight k i < 1576 ∧
    ∀ l n : Nat, l < 32 → (l+32*n) / 4 = earlier s q → (l+32*n) % 4 = k.val →
      l = packLane s q k ∧ n = 0 := by
  simp only [packLane,inputOffset,weight,earlier]
  split <;> refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,fun _ _ _ _ _ => by omega⟩

theorem weightAt (k i : Fin 4) : weight k i < 1584 := by unfold weight; omega

theorem uniqueWeight {k i l j : Fin 4} (h : weight k i = weight l j) :
    k = l ∧ i = j := by unfold weight at h; omega

-- [send channel 0, send channel 1, recv channel 0, recv channel 1]
-- with 2 peers per block, 4 rows per peer and 1584 bytes per row.
def offset (bank q b : Nat) := (bank*4 + q%4)*1584 + b
def arrival (s : Fin 2) (q b : Nat) := offset (4+s.val) q b
def staging (q b : Nat) := offset 1 q b

theorem bankBound {bank q b : Nat} (n : bank < 8) (hb : b < 1584) :
    offset bank q b < 50688 := by unfold offset; omega

theorem sameByte {j k u q a b : Nat} (ha : a < 1584) (hb : b < 1584) :
    offset j u a = offset k q b ↔ j = k ∧ u%4 = q%4 ∧ a = b := by
  unfold offset; omega

-- A remote packet is two contiguous rows, including the padding. The
-- second row starts 16 lanes later. The iteration is over the packet.
def index (q b : Nat) := q%2*1584 + b
def copyLane (q b : Nat) := index q b % 32

theorem packet {q b : Nat} (hq : q < 64) (hb : b < 1584) :
    let base := q/2*2
    base + 2 ≤ 64 ∧ base%4 + 2 ≤ 4 ∧ index q b < 3168 ∧
    staging base 0 + index q b = staging q b ∧
    arrival 0 base 0 + index q b = arrival 0 q b ∧
    copyLane q b = (16*(q%2)+b)%32 ∧
    ∃ it, copyLane q b + 32*it = index q b ∧
      ∀ l t, l < 32 → l + 32*t = index q b → l = copyLane q b ∧ t = it := by
  simp only [arrival,staging,offset,index,copyLane]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    (q%2*1584+b)/32,by omega,fun _ _ _ _ => by omega⟩

-- Both stages have 16 possible versions per slot plus the incoming cut.
theorem versions {q t : Nat} :
    (t < 64 ∧ t % 4 = q % 4) ↔ (∃ g : Fin 16, t = 4*g.val + q%4) := by
  constructor
  · intro h; exact ⟨⟨t/4,by omega⟩,by change t = 4*(t/4) + q%4; omega⟩
  · rintro ⟨g,rfl⟩; omega

set_option maxHeartbeats 4000000 in
theorem tags : ∀ s, ∀ q : Fin 64, ∀ k,
    (Sampled.src s q.val k).2 < 4294967296 ∧
    (earlier s q.val = 1 ↔ (Sampled.src s q.val 0).1 < 16) := by decide +kernel

#assert_proof_axioms packSite
#assert_proof_axioms uniqueWeight
#assert_proof_axioms packet
#assert_proof_axioms versions
#assert_proof_axioms tags

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Origin
