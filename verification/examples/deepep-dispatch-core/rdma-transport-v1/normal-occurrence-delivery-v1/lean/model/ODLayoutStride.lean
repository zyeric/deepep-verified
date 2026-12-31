import Init

/-! Index and reduction lemmas for a positive stride. The range is
half-open and its starting index need not be zero. -/
namespace Q1.OccurrenceDelivery.LayoutSource.Stride

def rounds {stride : Nat} (count : Nat) (lane : Fin stride) : Nat :=
  if lane.val < count then (count - 1 - lane.val) / stride + 1 else 0

theorem roundLive {stride : Nat} (positive : 0 < stride) (count : Nat)
    (lane : Fin stride) (n : Nat) :
    lane.val + stride * n < count ↔ n < rounds count lane := by
  by_cases first : lane.val < count
  · rw [rounds,ite_eq_left first]
    constructor
    · intro live
      have mul : n * stride ≤ count - 1 - lane.val := by
        rw [Nat.mul_comm n stride]
        omega
      have div := (Nat.le_div_iff_mul_le positive).mpr mul
      omega
    · intro live
      have div : n ≤ (count - 1 - lane.val) / stride := by omega
      have mul := (Nat.le_div_iff_mul_le positive).mp div
      rw [Nat.mul_comm n stride] at mul
      omega
  · rw [rounds,ite_eq_right first]
    omega

theorem tailStops {stride : Nat} (positive : 0 < stride) (start count : Nat)
    (lane : Fin stride) (n : Nat) (late : rounds count lane ≤ n) :
    start + count ≤ start + lane.val + stride * n := by
  have stopped : ¬ lane.val + stride * n < count :=
    fun live => (Nat.not_lt_of_ge late) ((roundLive positive count lane n).mp live)
  omega

def walk {stride : Nat} (start count : Nat) (lane : Fin stride) : List Nat :=
  List.range' (start + lane.val) (rounds count lane) stride

def bucket {stride : Nat} (start count : Nat) (lane : Fin stride) : List Nat :=
  (List.range' start count).filter fun i => decide ((i - start) % stride = lane.val)

theorem memWalk {stride start count i : Nat} (positive : 0 < stride) {lane : Fin stride} :
    i ∈ walk start count lane ↔
      start ≤ i ∧ i < start + count ∧ (i - start) % stride = lane.val := by
  rw [walk,List.mem_range']
  constructor
  · rintro ⟨n,hn,rfl⟩
    have live := (roundLive positive count lane n).mpr hn
    have off : start + lane.val + stride * n - start = lane.val + stride * n := by
      omega
    exact ⟨by omega,by omega,by
      rw [off,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lane.isLt]⟩
  · rintro ⟨lo,hi,rem⟩
    have off : i - start = lane.val + stride * ((i - start) / stride) := by
      rw [← rem]
      exact (Nat.mod_add_div (i - start) stride).symm
    refine ⟨(i-start)/stride,(roundLive positive count lane _).mp (by omega),by omega⟩

theorem memBucket {stride start count i : Nat} {lane : Fin stride} :
    i ∈ bucket start count lane ↔
      start ≤ i ∧ i < start + count ∧ (i - start) % stride = lane.val := by
  simp only [bucket,List.mem_filter,List.mem_range'_1,decide_eq_true_eq,and_assoc]

/-- Monotonic within-lane order agrees with filtering the source interval. -/
theorem walk_eq_bucket {stride : Nat} (positive : 0 < stride) (start count : Nat)
    (lane : Fin stride) : walk start count lane = bucket start count lane := by
  have walkSorted : (walk start count lane).Pairwise (· < ·) :=
    List.pairwise_lt_range' stride positive
  have bucketSorted : (bucket start count lane).Pairwise (· < ·) :=
    (List.pairwise_lt_range' (s:=start) (n:=count) 1).filter _
  have perm : (walk start count lane).Perm (bucket start count lane) :=
    (List.perm_ext_iff_of_nodup (walkSorted.imp Nat.ne_of_lt)
      (bucketSorted.imp Nat.ne_of_lt)).mpr fun _ => (memWalk positive).trans memBucket.symm
  exact List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ => Nat.le_antisymm)
    (walkSorted.imp Nat.le_of_lt) (bucketSorted.imp Nat.le_of_lt) perm

def byStride (stride start count : Nat) : List Nat :=
  (List.finRange stride).flatMap (walk start count)

theorem memByStride {stride start count i : Nat} (positive : 0 < stride) :
    i ∈ byStride stride start count ↔ i ∈ List.range' start count := by
  rw [byStride,List.mem_flatMap,List.mem_range'_1]
  constructor
  · rintro ⟨lane,_,seen⟩
    exact ⟨((memWalk positive).mp seen).1,((memWalk positive).mp seen).2.1⟩
  · rintro ⟨lo,hi⟩
    let lane : Fin stride := ⟨(i-start)%stride,Nat.mod_lt _ positive⟩
    exact ⟨lane,List.mem_finRange lane,(memWalk positive).mpr ⟨lo,hi,rfl⟩⟩

theorem byStrideNodup {stride : Nat} (positive : 0 < stride) (start count : Nat) :
    (byStride stride start count).Nodup := by
  change List.Pairwise (· ≠ ·) ((List.finRange stride).flatMap (walk start count))
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => List.nodup_range' stride positive,?_⟩
  have distinct : (List.finRange stride).Pairwise (· ≠ ·) := List.nodup_finRange stride
  apply distinct.imp
  intro a b different i iSeen j jSeen equal
  subst j
  exact different (Fin.ext (((memWalk positive).mp iSeen).2.2.symm.trans
    ((memWalk positive).mp jSeen).2.2))

theorem byStridePerm {stride : Nat} (positive : 0 < stride) (start count : Nat) :
    (byStride stride start count).Perm (List.range' start count) :=
  (List.perm_ext_iff_of_nodup (byStrideNodup positive start count) (List.nodup_range' 1)).mpr
    fun _ => memByStride positive

private theorem sumFlatMap {α β : Type} (xs : List α) (f : α → List β) (weight : β → Nat) :
    ((xs.flatMap f).map weight).sum = (xs.map fun x => ((f x).map weight).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,ih]

/-- The order of lane-local reductions can change without changing the
total contribution from the original token interval. -/
theorem aggregate {stride : Nat} (positive : 0 < stride) (start count : Nat)
    (weight : Nat → Nat) :
    ((List.finRange stride).map fun lane => ((walk start count lane).map weight).sum).sum =
      ((List.range' start count).map weight).sum :=
  (sumFlatMap _ _ _).symm.trans (((byStridePerm positive start count).map weight).sum_nat)

theorem aggregateFlags {stride : Nat} (positive : 0 < stride) (start count : Nat)
    (flag : Nat → Bool) :
    ((List.finRange stride).map fun lane =>
      ((walk start count lane).map fun i => if flag i then 1 else 0).sum).sum =
      ((List.range' start count).map fun i => if flag i then 1 else 0).sum :=
  aggregate positive start count (fun i => if flag i then 1 else 0)

#print axioms roundLive
#print axioms walk_eq_bucket
#print axioms byStridePerm
#print axioms aggregate

end Q1.OccurrenceDelivery.LayoutSource.Stride
