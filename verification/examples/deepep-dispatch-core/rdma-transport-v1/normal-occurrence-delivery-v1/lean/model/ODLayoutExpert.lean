import ODLayoutFold

/-!
Per-expert cells in layout.cu are incremented once per position. The
last block may be partial and is guarded before indexing. This path
has no dependence on rank width, weights, rank flags or metadata.
-/
namespace Q1.OccurrenceDelivery.LayoutSource

def expertOffset (total block e : Nat) : Option Nat :=
  let x := castID e
  if ((block * 4 : Nat) : Int) ≤ x ∧ x < ((min (block * 4 + 4) total : Nat) : Int) then
    some (x.toNat - block * 4)
  else none

theorem expertOffset_bound {total block e j : Nat}
    (h : expertOffset total block e = some j) :
    j < 4 ∧ block * 4 + j < total ∧ block * 4 + j = (castID e).toNat := by
  simp only [expertOffset] at h
  split at h
  · have eq := Option.some.inj h
    omega
  · contradiction

theorem expertOffset_at {total e : Nat} (lt : e < total) (x : Nat) :
    expertOffset total (e / 4) x = some (e % 4) ↔ castID x = (e : Int) := by
  simp only [expertOffset]
  split
  · rw [Option.some.injEq]
    omega
  · constructor
    · intro h; contradiction
    · intro eq; omega

def bump (total block : Nat) (ids : Pos → Nat) (c : Counters) (k : Pos) : Counters :=
  match expertOffset total block (ids k) with
  | none => c
  | some localID => fun j => if localID = j then c j + 1 else c j

theorem bump_value (total block : Nat) (ids : Pos → Nat)
    (ks : List Pos) (c : Counters) (j : Nat) :
    ks.foldl (bump total block ids) c j =
      c j + (ks.filter (fun k => decide (expertOffset total block (ids k) = some j))).length := by
  induction ks generalizing c with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons,ih]
    cases cell : expertOffset total block (ids k) with
    | none => simp [bump,cell]
    | some q =>
      by_cases eq : q = j <;> simp [bump,cell,eq] <;> omega

def expertCount (total : Nat) (ids : Pos → Nat) (e : Nat) : Nat :=
  (List.finRange 4).foldl (bump total (e / 4) ids) (fun _ => 0) (e % 4)

theorem expertCount_bound (total : Nat) (ids : Pos → Nat) (e : Nat) :
    expertCount total ids e ≤ 4 := by
  rw [expertCount,bump_value,Nat.zero_add]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

theorem expertCount_cast {total e : Nat} (lt : e < total) (ids : Pos → Nat) :
    expertCount total ids e =
      ((List.finRange 4).filter fun k => decide (castID (ids k) = (e : Int))).length := by
  rw [expertCount,bump_value,Nat.zero_add]
  simp only [expertOffset_at lt]

theorem expertCount_value {total e : Nat} {ids : Pos → Nat}
    (lt : e < total) (small : total ≤ 2147483648)
    (legal : ∀ k, ids k = invalid ∨ ids k < 2147483648) :
    expertCount total ids e = ((List.finRange 4).filter fun k => decide (ids k = e)).length := by
  rw [expertCount_cast lt]
  apply congrArg List.length
  apply List.filter_congr
  intro k _
  rcases legal k with no | ok
  · rw [no,cast_invalid]
    simp [show (-1 : Int) ≠ (e : Int) by omega,show invalid ≠ e by unfold invalid; omega]
  · simp [cast_valid ok]
    omega

#print axioms expertOffset_bound
#print axioms expertOffset_at
#print axioms bump_value
#print axioms expertCount_bound
#print axioms expertCount_cast
#print axioms expertCount_value
end Q1.OccurrenceDelivery.LayoutSource
