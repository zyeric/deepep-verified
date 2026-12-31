import RouteConservation
import Window

/-! One logical channel. Channel-local positions are used for warp assignment.
The original token number is retained in the record image. No completed log,
publication schedule, or receiver output is part of the input. -/
namespace Q1.Progress
open N9.ForwarderBatch
open N9.CoordinatorWindow (selected hits)
abbrev D := Fin 2
abbrev S := Source
abbrev R := Reader
abbrev W := Fin 7

structure Launch where
  length : S → Nat
  cut : S → Nat
  mask : S → D → Nat → Fin 256
  nvlLag : Fin 3 := 0

structure Input where
  first : S → Nat
  count : S → Nat
  mask : S → D → Nat → Fin 256
  nvlLag : Fin 3 := 0

def Launch.split (a : Launch) (s : S) := min (a.cut s) (a.length s)

def Launch.slice (a : Launch) (c : Fin 2) : Input where
  first s := if c = 0 then 0 else a.split s
  count s := if c = 0 then a.split s else a.length s - a.split s
  mask := a.mask
  nvlLag := a.nvlLag

theorem two (c : Fin 2) : c = 0 ∨ c = 1 := by decide +revert

theorem Launch.partition (a : Launch) (s : S) (t : Nat) :
    (t < (a.slice 0).count s ↔ t < a.length s ∧ t < a.cut s) ∧
    ((a.slice 1).first s ≤ t ∧ t - (a.slice 1).first s < (a.slice 1).count s ↔
      t < a.length s ∧ a.cut s ≤ t) := by
  simp [slice,split]; omega

namespace Input
variable (a : Input)

def flags (s : S) (d : D) (t : Nat) : Nat := (a.mask s d (a.first s + t)).val

def tokens (d : D) (s : S) :=
  (List.range (a.count s)).filter (fun t => a.flags s d t != 0)

def total (d : D) (s : S) := (a.tokens d s).length

def warp (t : Nat) : W := ⟨t % 7, Nat.mod_lt _ (by decide)⟩

def ticket (d : D) (s : S) (t : Nat) := (a.tokens d s).idxOf t

theorem mem (d s t) : t ∈ a.tokens d s ↔ t < a.count s ∧ a.flags s d t ≠ 0 := by
  simp [tokens]

theorem ordered (d s) : (a.tokens d s).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem ticket_lt {d s t} (hit : t ∈ a.tokens d s) :
    a.ticket d s t < a.total d s := List.idxOf_lt_length_of_mem hit

theorem lookup {d s t} (hit : t ∈ a.tokens d s) :
    (a.tokens d s)[a.ticket d s t]'(a.ticket_lt hit) = t :=
  List.getElem_idxOf (a.ticket_lt hit)

theorem earlier {d s t i} (hit : t ∈ a.tokens d s) (before : i < a.ticket d s t) :
    ∃ u ∈ a.tokens d s, u < t ∧ a.ticket d s u = i := by
  have hi := Nat.lt_trans before (a.ticket_lt hit)
  refine ⟨(a.tokens d s)[i]'hi,List.getElem_mem hi,?_,?_⟩
  · have h := (a.ordered d s).rel_getElem_of_lt hi (a.ticket_lt hit) before
    rwa [a.lookup hit] at h
  · exact List.Nodup.idxOf_getElem ((a.ordered d s).imp (fun h => Nat.ne_of_lt h)) i hi

theorem atTicket {d s i} (hi : i < a.total d s) :
    ∃ t ∈ a.tokens d s, a.ticket d s t = i :=
  ⟨_,List.getElem_mem hi,List.Nodup.idxOf_getElem
    ((a.ordered d s).imp (fun h => Nat.ne_of_lt h)) i hi⟩

def records (d : D) (s : S) : List RecordImage :=
  (a.tokens d s).map (fun t => ⟨s,a.first s + t,a.flags s d t⟩)

def rowCount (d : D) (r : R) (s : S) :=
  ((a.tokens d s).filter (fun t => (a.flags s d t).testBit r.val)).length

def encode (n : Nat) := -(n : Int) - 1

/-- N9's owner uses block zero. Normalize to the logical reader after
the channel-dependent warp permutation. Prefixes are rebased locally. -/
def cfg (d : D) (r : R) : Inputs where
  owner := N9.CoordinatorWindow.Projected.activeOwner d r
  metadata s := ⟨-1,encode (a.rowCount d r s),-1,encode (a.total d s)⟩
  records := a.records d
  rdmaCapacity := 4
  nvlCapacity := 4
  nvlChunk := 2

@[simp] theorem logical (d r) : (a.cfg d r).owner.reader = r := by
  change (N9.CoordinatorWindow.Projected.activeOwner d r).reader = r
  decide +revert

@[simp] theorem size (d r s) : (a.cfg d r).total s = a.total d s := by
  simp [Inputs.total,cfg,PrefixWords.remaining,decodePrefix,encode]; omega

theorem formed (d r) : (a.cfg d r).wellFormed := by
  refine ⟨by change 0 < 4; decide,by change 0 < 2; decide,by change 2 ≤ 4; decide,fun s => ⟨?_,?_⟩⟩
  · simp [PrefixWords.ready,cfg,PrefixWords.remaining,decodePrefix,encode] <;> omega
  · rw [size]
    simp [cfg,records,total]

theorem routed {d s t} (r : R) (hit : t ∈ a.tokens d s) :
    (a.cfg d r).routed s (a.ticket d s t) = (a.flags s d t).testBit r.val := by
  simp only [Inputs.routed,logical,Inputs.mask]
  change ((((a.records d s)[a.ticket d s t]?).map RecordImage.mask).getD 0).testBit r.val = _
  simp [records,List.getElem?_eq_getElem (a.ticket_lt hit),a.lookup hit]

theorem countHits (d r s) (n : Nat) (bound : n ≤ a.total d s) :
    hits (a.cfg d r) s n =
    (((a.tokens d s).take n).filter (fun t => (a.flags s d t).testBit r.val)).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < (a.tokens d s).length := bound
    have e := a.routed r (d := d) (s := s) (t := (a.tokens d s)[n]) (List.getElem_mem h)
    have pos : a.ticket d s (a.tokens d s)[n] = n :=
      List.Nodup.idxOf_getElem ((a.ordered d s).imp (fun l => Nat.ne_of_lt l)) n h
    rw [pos] at e
    rw [hits,ih (Nat.le_of_lt h),List.take_succ_eq_append_getElem h,e,List.filter_append]
    cases b : (a.flags s d (a.tokens d s)[n]).testBit r.val <;> simp [b]

def rows (d : D) (r : R) := selected (a.cfg d r) (a.total d)

theorem rows_eq (d r) : a.rows d r = a.rowCount d r 0 + a.rowCount d r 1 := by
  unfold rows selected
  rw [countHits _ _ _ _ _ (Nat.le_refl _),countHits _ _ _ _ _ (Nat.le_refl _)]
  simp [total,rowCount]

/-- Zero lag is the source's head store at each completed receive.
The other two settings are the separate D6 delayed-credit policies. -/
def policy (d : D) (r : R) : N9.Batching.Policy := ⟨a.rows d r, a.nvlLag.val + 1, false⟩

theorem policy_valid (d r) : (a.policy d r).valid := by
  change 1 ≤ a.nvlLag.val + 1 ∧ a.nvlLag.val + 1 ≤ 3
  omega

end Input

#assert_proof_axioms Launch.partition
#assert_proof_axioms Input.earlier
#assert_proof_axioms Input.routed
#assert_proof_axioms Input.rows_eq
end Q1.Progress
