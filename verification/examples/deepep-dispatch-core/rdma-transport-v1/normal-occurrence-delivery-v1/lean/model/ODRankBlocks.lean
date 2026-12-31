import ODContiguous

/-!
An arithmetic correspondence for the ordinary, non-cached 16-rank case.
The host size guards below are explicit hypotheses. Rank hits are counted
from positions using the layout kernel's group bounds and division.
This file neither generates reception rows nor executes CUDA.
-/
namespace Q1.OccurrenceDelivery.RankBlocks

variable {total width e : Nat} {b : Batch} {p : Tok}

/-- Here total is the length of the per-expert count vector, before
narrowing to int. The bound follows from 16 ranks and the local cap 1024. -/
theorem host_bounds (positive : 0 < total) (divisible : total % 16 = 0)
    (cap : total / 16 ≤ 1024) :
    0 < total / 16 ∧ total / 16 * 16 = total ∧ total ≤ 16384 ∧
      total / 16 * 16 < 2147483648 := by
  omega

def rankStart (d : Fin 2) : Nat := 8 * d.val
def rankStop (d : Fin 2) : Nat := min (rankStart d + 8) 16

theorem rank_stop (d : Fin 2) : rankStop d = rankStart d + 8 := by
  unfold rankStop rankStart
  exact Nat.min_eq_left (by omega)

/-- The containing group is checked first. The quotient then selects
one of its eight readers. No search or destination default is used. -/
def hit (z : Dest) (width e : Nat) : Prop :=
  rankStart z.1 * width ≤ e ∧ e < rankStop z.1 * width ∧
    e / width - rankStart z.1 = z.2.val

instance (z : Dest) (width e : Nat) : Decidable (hit z width e) := by
  unfold hit
  infer_instance

theorem hit_iff (positive : 0 < width) (z : Dest) :
    hit z width e ↔ Owns (uniformLayout width) z e := by
  unfold hit
  rw [rank_stop,← Nat.le_div_iff_mul_le positive,← Nat.div_lt_iff_lt_mul positive]
  change _ ↔ (rankStart z.1 + z.2.val) * width ≤ e ∧
    e < (rankStart z.1 + z.2.val) * width + width
  rw [Uniform.bucket_iff _ positive]
  omega

theorem hit_owner (range : e < width * 16) (z : Dest) :
    hit z width e ↔ z = owner (uniformLayout width) e := by
  rw [hit_iff (by omega),uniformOwner range]
  exact uniformOwns_iff range z

theorem guarded_index {z : Dest} (positive : 0 < width)
    (lo : rankStart z.1 * width ≤ e) (hi : e < rankStop z.1 * width) :
    rankStart z.1 ≤ e / width ∧ e / width - rankStart z.1 < 8 := by
  rw [rank_stop] at hi
  have first := (Nat.le_div_iff_mul_le positive).mpr lo
  have last := (Nat.div_lt_iff_lt_mul positive).mpr hi
  omega

def slots (b : Batch) (p : Tok) (width : Nat) (z : Dest) : List Pos :=
  (List.finRange 4).filter fun k => decide (hit z width (b.idx p k))

theorem slots_bound (b : Batch) (p : Tok) (width : Nat) (z : Dest) :
    (slots b p width z).length ≤ 4 :=
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

theorem slot_iff (positive : 0 < width) (k : Pos) (z : Dest) :
    k ∈ slots b p width z ↔ Owns (uniformLayout width) z (b.idx p k) := by
  rw [slots,List.mem_filter,decide_eq_true_eq,hit_iff positive]
  exact ⟨And.right,fun h => ⟨List.mem_finRange k,h⟩⟩

theorem count_iff (positive : 0 < width) (z : Dest) :
    0 < (slots b p width z).length ↔
      ∃ k, Owns (uniformLayout width) z (b.idx p k) := by
  rw [List.length_pos_iff_exists_mem]
  exact exists_congr fun k => slot_iff positive k z

theorem host_routing (ok : Legal b) (positive : 0 < total)
    (divisible : total % 16 = 0) (cap : total / 16 ≤ 1024)
    (range : ∀ p, InBatch b p → ∀ k, b.idx p k ≠ invalid → b.idx p k < total) :
    Routing b (uniformLayout (total / 16)) := by
  obtain ⟨_,eq,_,small⟩ := host_bounds positive divisible cap
  apply uniformRouting ok small
  intro p hp k hk
  rw [eq]
  exact range p hp k hk

theorem legal_not_enough :
    16384 < (2147483648 : Nat) ∧
      ∀ z, ¬ Owns (uniformLayout (16384 / 16)) z 16384 := by
  refine ⟨by decide,?_⟩
  intro z hz
  exact (by decide : ¬ (16384 : Nat) < (16384 / 16) * 16) (uniformRange_iff.mp ⟨z,hz⟩)

theorem tail_gap :
    (16 : Nat) < 17 ∧ ∀ z, ¬ Owns (uniformLayout (17 / 16)) z 16 := by
  refine ⟨by decide,?_⟩
  intro z hz
  exact (by decide : ¬ (16 : Nat) < (17 / 16) * 16) (uniformRange_iff.mp ⟨z,hz⟩)

#print axioms host_bounds
#print axioms hit_iff
#print axioms hit_owner
#print axioms guarded_index
#print axioms count_iff
#print axioms host_routing
#print axioms legal_not_enough
#print axioms tail_gap

end Q1.OccurrenceDelivery.RankBlocks
