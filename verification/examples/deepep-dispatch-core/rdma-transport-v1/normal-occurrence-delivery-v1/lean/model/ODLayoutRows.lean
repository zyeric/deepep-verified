import ODLayoutMask

/-!
The rank counter in layout.cu adds one for a nonempty local array cell.
This sum takes one bit per original token, independently of any queue,
cut or receive position. In particular two copies of an ID still use
a single row at that reader.
-/
namespace Q1.OccurrenceDelivery.LayoutSource

def rankTokens (b : Batch) (w : Nat) (d : Fin 2) (r : Fin 8) (s : Src) : List Nat :=
  (List.range (b.length s)).filter fun t => flag d w (b.idx (s,t)) r

def rankRows (b : Batch) (w : Nat) (d : Fin 2) (r : Fin 8) (s : Src) : Nat :=
  (rankTokens b w d r s).length

def domainRows (b : Batch) (w : Nat) (d : Fin 2) (s : Src) : Nat :=
  ((List.range (b.length s)).filter fun t => decide (0 < domainCount d w (b.idx (s,t)))).length

theorem mem_rankTokens (b : Batch) (w : Nat) (d : Fin 2) (r : Fin 8) (s : Src) (t : Nat) :
    t ∈ rankTokens b w d r s ↔ t < b.length s ∧ 0 < rankCount d w (b.idx (s,t)) r := by
  simp [rankTokens,flag]

theorem rankRows_bound (b : Batch) (w : Nat) (d : Fin 2) (r : Fin 8) (s : Src) :
    rankRows b w d r s ≤ b.length s := by
  unfold rankRows rankTokens
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem domainRows_bound (b : Batch) (w : Nat) (d : Fin 2) (s : Src) :
    domainRows b w d s ≤ b.length s := by
  unfold domainRows
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

/-- Non-strict row bound with the exact last good and first bad values. -/
theorem row_budget (n : Nat) : n * 96 < 4294967296 ↔ n ≤ 44739242 := by omega

theorem row_boundary :
    44739242 * 96 = 4294967232 ∧ 44739243 * 96 = 4294967328 := by decide

#print axioms mem_rankTokens
#print axioms rankRows_bound
#print axioms domainRows_bound
#print axioms row_budget
#print axioms row_boundary
end Q1.OccurrenceDelivery.LayoutSource
