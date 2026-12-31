import ODLayoutReduction

/-! Source indices in elements. An address bound covers index
arithmetic only. It gives no allocation, alignment or memory-order fact. -/
namespace Q1.OccurrenceDelivery.LayoutSource.Address
open RankBlocks

def rank (d : Fin 2) (r : Fin 8) : Nat := 8*d.val + r.val

def field (t : Nat) (d : Fin 2) (r : Fin 8) : Nat := 16*t + rank d r

theorem rank_decode (d : Fin 2) (r : Fin 8) :
    rank d r < 16 ∧ rank d r / 8 = d.val ∧ rank d r % 8 = r.val := by
  unfold rank
  omega

theorem field_decode (t : Nat) (d : Fin 2) (r : Fin 8) :
    field t d r / 16 = t ∧ field t d r % 16 / 8 = d.val ∧
    field t d r % 8 = r.val ∧ field t d r = 16*t + 8*d.val + r.val ∧
    (16*t + 8*d.val) % 8 = 0 := by
  unfold field rank
  omega

theorem field_unique {t i : Nat} {d g : Fin 2} {r q : Fin 8}
    (same : field t d r = field i g q) : t = i ∧ d = g ∧ r = q := by
  have left := field_decode t d r
  have right := field_decode i g q
  rw [same] at left
  exact ⟨by omega,Fin.ext (by omega),Fin.ext (by omega)⟩

theorem field_route (t : Nat) (d : Fin 2) (r : Fin 8) :
    t*16 + (r.val + rankStart d) = field t d r ∧
      t*16 + d.val*8 + r.val = field t d r := by
  unfold field rank rankStart
  omega

def safeShifts (T : Nat) : Prop :=
  ∀ t, t < T → t * 16 < 2147483648

theorem shifts_iff (T : Nat) : safeShifts T ↔ T ≤ 134217728 := by
  constructor
  · intro h
    by_cases good : T ≤ 134217728
    · exact good
    · have bad := h 134217728 (by omega)
      omega
  · intro ok t live
    omega

theorem live_offsets {T t : Nat} (ok : T ≤ 134217728) (live : t < T)
    (d : Fin 2) (r : Fin 8) (k : Pos) :
    4*t + k.val < 4*T ∧ 4*t + k.val < 2147483648 ∧
    field t d r < 16*T ∧ field t d r < 2147483648 ∧
    t + 256 < 2147483648 ∧ T + 2 < 2147483648 ∧ T + 31 < 2147483648 ∧
    8*(4*t+k.val)+7 < 2^63 ∧ 1536*t+1535 < 2^63 := by
  unfold field rank
  omega

theorem last_increment {T : Nat} (ok : T ≤ 134217728) (lane : Fin 256) :
    T ≤ lane.val + 256*rounds T lane ∧
    lane.val + 256*rounds T lane ≤ T+255 ∧
    lane.val + 256*rounds T lane < 2147483648 := by
  unfold rounds
  omega

theorem partial_bounds {T m : Nat} {f : Nat → Nat} (ok : T ≤ 134217728)
    (slots : m ≤ 4) (each : ∀ t, f t ≤ m) (lane : Fin 256) (i j : Nat) :
    (((laneWalk T lane).take i).map f).sum < 2147483648 ∧
    (((List.finRange 256).take j).map (laneSum T f)).sum < 2147483648 := by
  have total := Nat.le_trans (sum_limit (T := T) each) (Nat.mul_le_mul_left T slots)
  have h := running_le T f lane i j
  omega

def expertBlocks (total : Nat) : Nat := (total + 4 - 1) / 4
def blocks (total : Nat) : Nat := expertBlocks total + (16 + 8 - 1) / 8

theorem expert_path (total sm : Nat) :
    sm < expertBlocks total ↔ sm * 4 < min (sm * 4 + 4) total := by
  unfold expertBlocks
  omega

theorem grid (total sm : Nat) :
    sm < blocks total ↔ sm < expertBlocks total ∨
      ∃ d : Fin 2, sm = expertBlocks total + d.val := by
  unfold blocks
  constructor
  · intro live
    by_cases e : sm < expertBlocks total
    · exact Or.inl e
    · exact Or.inr ⟨⟨sm - expertBlocks total,by omega⟩,by simp; omega⟩
  · rintro (early | ⟨d,eq⟩) <;> omega

theorem rank_path (total : Nat) (d : Fin 2) :
    let sm := expertBlocks total + d.val
    ¬ sm * 4 < min (sm * 4 + 4) total ∧
    (sm - expertBlocks total) * 8 = rankStart d ∧
    min ((sm - expertBlocks total) * 8 + 8) 16 = rankStop d ∧
    rankStart d / 8 = d.val ∧ rankStop d / 8 = d.val + 1 := by
  dsimp only
  rw [← expert_path,rank_stop]
  unfold rankStart
  omega

theorem expert_writer {e total : Nat} (live : e < total) :
    e / 4 < expertBlocks total ∧ e % 4 < 4 ∧
      e / 4 * 4 + e % 4 = e ∧
      ∀ sm j, j < 4 → sm * 4 + j = e → sm = e / 4 ∧ j = e % 4 := by
  unfold expertBlocks
  constructor
  · omega
  refine ⟨by omega,by omega,?_⟩
  intro sm j localID atExpert
  omega

theorem grid_limits {total : Nat} (positive : 0 < total) (divisible : total % 16 = 0)
    (cap : total/16 ≤ 1024) :
    1 ≤ total/16 ∧ total ≤ 16384 ∧ expertBlocks total = 4*(total/16) ∧
    blocks total = 4*(total/16)+2 ∧ blocks total ≤ 4098 ∧
    (total/2 ≤ 512 ↔ total/16 ≤ 64) ∧
    (∀ sm, sm < blocks total → sm*4+255 < 2147483648) := by
  unfold blocks expertBlocks
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro sm live
  omega

#print axioms rank_decode
#print axioms field_decode
#print axioms field_unique
#print axioms field_route
#print axioms shifts_iff
#print axioms live_offsets
#print axioms last_increment
#print axioms partial_bounds
#print axioms expert_path
#print axioms grid
#print axioms rank_path
#print axioms expert_writer
#print axioms grid_limits
end Q1.OccurrenceDelivery.LayoutSource.Address
