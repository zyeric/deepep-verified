import ODRankBlocks

/-!
The two rank blocks of layout.cu, for a single token and four raw IDs.
Each step chooses at most one local index after its signed bounds checks.
A counter update is a functional store. The same scan instantiated with
different address functions gives the two local counter arrays.
-/
namespace Q1.OccurrenceDelivery.LayoutSource
open RankBlocks

/-- A raw uint64 representation of a signed ID, followed by the low-word
int32 interpretation used for the layout test. Only the valid domain and
the all-ones sentinel are needed by the main theorem. -/
def castID (e : Nat) : Int :=
  let x := e % 4294967296
  if x < 2147483648 then Int.ofNat x else Int.ofNat x - 4294967296

theorem cast_valid {e : Nat} (h : e < 2147483648) : castID e = (e : Int) := by
  unfold castID
  rw [Nat.mod_eq_of_lt (by omega : e < 4294967296)]
  exact ite_eq_left h

theorem cast_invalid : castID invalid = -1 := by decide

def offset (d : Fin 2) (w e : Nat) : Option Nat :=
  let i := castID e
  if ((rankStart d * w : Nat) : Int) ≤ i ∧ i < ((rankStop d * w : Nat) : Int) then
    some (i.toNat / w - rankStart d)
  else none

theorem offset_invalid (d : Fin 2) (w : Nat) : offset d w invalid = none := by
  unfold offset
  rw [cast_invalid]
  exact ite_eq_right (by omega)

theorem offset_bound {d : Fin 2} {w e j : Nat}
    (h : offset d w e = some j) :
    0 < w ∧ rankStart d ≤ (castID e).toNat / w ∧ j < 8 := by
  simp only [offset] at h
  split at h
  · rename_i hi
    have pos : 0 < w := by
      by_cases z : w = 0
      · simp [z] at hi
        omega
      · omega
    have lo : rankStart d * w ≤ (castID e).toNat := by omega
    have bound : (castID e).toNat < rankStop d * w := by omega
    have both := guarded_index (z := (d,0)) pos lo bound
    exact ⟨pos,both.1, (Option.some.inj h) ▸ both.2⟩
  · contradiction

theorem offset_hit {w e : Nat} (ok : e = invalid ∨ e < 2147483648)
    (small : w * 16 < 2147483648) (z : Dest) :
    offset z.1 w e = some z.2.val ↔ hit z w e := by
  rcases ok with rfl | valid
  · rw [offset_invalid]
    have last : rankStop z.1 * w ≤ 16 * w :=
      Nat.mul_le_mul_right w (Nat.min_le_right _ _)
    constructor
    · intro no; contradiction
    · intro h
      have upper := h.2.1
      unfold invalid at upper
      omega
  · simp only [offset,cast_valid valid,Int.ofNat_le,Int.ofNat_lt,Int.toNat_natCast]
    unfold hit
    split
    · rename_i bounds
      exact ⟨fun h => ⟨bounds.1,bounds.2,Option.some.inj h⟩,
        fun h => congrArg some h.2.2⟩
    · rename_i bad
      exact ⟨fun h => by contradiction,fun h => False.elim (bad ⟨h.1,h.2.1⟩)⟩

abbrev Counters := Nat → Nat

def update (toCell : Nat → Nat) (d : Fin 2) (w : Nat)
    (ids : Pos → Nat) (c : Counters) (k : Pos) : Counters :=
  match offset d w (ids k) with
  | none => c
  | some q => fun j => if toCell q = j then c j + 1 else c j

def scan (toCell : Nat → Nat) (d : Fin 2) (w : Nat) (ids : Pos → Nat) : Counters :=
  (List.finRange 4).foldl (update toCell d w ids) (fun _ => 0)

def rankCount (d : Fin 2) (w : Nat) (ids : Pos → Nat) (r : Fin 8) : Nat :=
  scan id d w ids r.val

def domainCount (d : Fin 2) (w : Nat) (ids : Pos → Nat) : Nat :=
  scan (fun q => q / 8) d w ids 0

theorem fold_value (toCell : Nat → Nat) (d : Fin 2) (w : Nat)
    (ids : Pos → Nat) (xs : List Pos) (c : Counters) (j : Nat) :
    xs.foldl (update toCell d w ids) c j =
      c j + (xs.filter fun k => decide ((offset d w (ids k)).map toCell = some j)).length := by
  induction xs generalizing c with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons,ih]
    cases cell : offset d w (ids k) with
    | none => simp [update,cell]
    | some q =>
      by_cases eq : toCell q = j <;> simp [update,cell,eq] <;> omega

theorem scan_bound (toCell : Nat → Nat) (d : Fin 2) (w : Nat)
    (ids : Pos → Nat) (j : Nat) : scan toCell d w ids j ≤ 4 := by
  rw [scan,fold_value,Nat.zero_add]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

theorem count_slots {b : Batch} {p : Tok} {w : Nat}
    (ok : Legal b) (hp : InBatch b p) (small : w * 16 < 2147483648) (z : Dest) :
    rankCount z.1 w (b.idx p) z.2 = (slots b p w z).length := by
  rw [rankCount,scan,fold_value,Nat.zero_add,slots]
  have eq : (fun k : Pos => decide ((offset z.1 w (b.idx p k)).map id = some z.2.val)) =
      (fun k : Pos => decide (hit z w (b.idx p k))) := by
    funext k
    simp only [Option.map_id,id_eq,offset_hit (ok p hp k).1 small z]
  rw [eq]

theorem domain_iff (d : Fin 2) (w : Nat) (ids : Pos → Nat) :
    0 < domainCount d w ids ↔ ∃ r, 0 < rankCount d w ids r := by
  simp only [domainCount,rankCount,scan,fold_value,Nat.zero_add,
    List.length_pos_iff_exists_mem,List.mem_filter,decide_eq_true_eq,Option.map_id,id_eq]
  constructor
  · rintro ⟨k,mem,h⟩
    cases eq : offset d w (ids k) with
    | none => simp [eq] at h
    | some j => exact ⟨⟨j,(offset_bound eq).2.2⟩,k,mem,eq⟩
  · rintro ⟨r,k,mem,h⟩
    exact ⟨k,mem,by rw [h]; simp only [Option.map_some,Nat.div_eq_of_lt r.isLt]⟩

#print axioms cast_valid
#print axioms cast_invalid
#print axioms offset_bound
#print axioms offset_hit
#print axioms fold_value
#print axioms count_slots
#print axioms scan_bound
#print axioms domain_iff
end Q1.OccurrenceDelivery.LayoutSource
