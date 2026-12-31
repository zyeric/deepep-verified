import Init

/-! Integer model of the 256-stride token loop and its reduction. -/
namespace Q1.OccurrenceDelivery.LayoutSource

/-- Quotient and remainder give exactly one lane and iteration. -/
theorem uniqueLaneRound (T i : Nat) (live : i < T) :
    ∃ (lane : Fin 256) (n : Nat), i = lane.val + 256 * n ∧
      lane.val + 256 * n < T ∧
      ∀ (other : Fin 256) (m : Nat), i = other.val + 256 * m →
        other = lane ∧ m = n := by
  let lane : Fin 256 := ⟨i % 256, Nat.mod_lt _ (by decide)⟩
  have atLane : i = lane.val + 256 * (i / 256) := (Nat.mod_add_div i 256).symm
  refine ⟨lane, i / 256, atLane, atLane ▸ live, ?_⟩
  intro other m atOther
  have h₁ := lane.isLt
  have h₂ := other.isLt
  have same : other.val = lane.val := by omega
  exact ⟨Fin.ext same, by omega⟩

/-- Number of successful tests for a lane starting at its own index.
The formula gives zero when the first test already fails. -/
def rounds (T : Nat) (lane : Fin 256) : Nat :=
  (T + 255 - lane.val) / 256

theorem roundLive (T : Nat) (lane : Fin 256) (n : Nat) :
    lane.val + 256 * n < T ↔ n < rounds T lane := by
  have bounded := lane.isLt
  unfold rounds
  omega

theorem tailStops (T : Nat) (lane : Fin 256) (n : Nat) (late : rounds T lane ≤ n) :
    T ≤ lane.val + 256 * n := by
  have dead : ¬ lane.val + 256 * n < T :=
    fun hit => (Nat.not_lt_of_ge late) ((roundLive T lane n).mp hit)
  exact Nat.le_of_not_gt dead

def laneWalk (T : Nat) (lane : Fin 256) : List Nat :=
  List.range' lane.val (rounds T lane) 256

def laneBucket (T : Nat) (lane : Fin 256) : List Nat :=
  (List.range T).filter fun i => decide (i % 256 = lane.val)

theorem memLaneBucket {T i : Nat} {lane : Fin 256} :
    i ∈ laneBucket T lane ↔ i < T ∧ i % 256 = lane.val := by
  simp only [laneBucket,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem memLaneWalk {T i : Nat} {lane : Fin 256} :
    i ∈ laneWalk T lane ↔ i < T ∧ i % 256 = lane.val := by
  rw [laneWalk,List.mem_range']
  constructor
  · rintro ⟨n,hn,rfl⟩
    have bound := lane.isLt
    exact ⟨(roundLive T lane n).mpr hn,by omega⟩
  · rintro ⟨live,rem⟩
    have eq : i = lane.val + 256 * (i / 256) := by
      rw [← rem]
      exact (Nat.mod_add_div i 256).symm
    refine ⟨i / 256,(roundLive T lane _).mp ?_,eq⟩
    rwa [← eq]

/-- The source loop and the filtered range agree even on within-lane order. -/
theorem laneWalk_eq_bucket (T : Nat) (lane : Fin 256) :
    laneWalk T lane = laneBucket T lane := by
  have walkSorted : (laneWalk T lane).Pairwise (· < ·) :=
    List.pairwise_lt_range' 256
  have bucketSorted : (laneBucket T lane).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have perm : (laneWalk T lane).Perm (laneBucket T lane) :=
    (List.perm_ext_iff_of_nodup (walkSorted.imp Nat.ne_of_lt)
      (bucketSorted.imp Nat.ne_of_lt)).mpr fun _ => memLaneWalk.trans memLaneBucket.symm
  exact List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ => Nat.le_antisymm)
    (walkSorted.imp Nat.le_of_lt) (bucketSorted.imp Nat.le_of_lt) perm

def allLanes (T : Nat) : List Nat :=
  (List.finRange 256).flatMap (laneWalk T)

theorem memAllLanes {T i : Nat} : i ∈ allLanes T ↔ i < T := by
  rw [allLanes,List.mem_flatMap]
  constructor
  · rintro ⟨lane,_,visits⟩
    exact (memLaneWalk.mp visits).1
  · intro live
    let lane : Fin 256 := ⟨i % 256, Nat.mod_lt _ (by decide)⟩
    exact ⟨lane,List.mem_finRange lane,memLaneWalk.mpr ⟨live,rfl⟩⟩

theorem allLanesNodup (T : Nat) : (allLanes T).Nodup := by
  change List.Pairwise (· ≠ ·) ((List.finRange 256).flatMap (laneWalk T))
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => List.nodup_range' 256,?_⟩
  have distinct : (List.finRange 256).Pairwise (· ≠ ·) := List.nodup_finRange 256
  apply distinct.imp
  intro a b different i iSeen j jSeen equal
  subst j
  exact different (Fin.ext ((memLaneWalk.mp iSeen).2.symm.trans (memLaneWalk.mp jSeen).2))

theorem allLanesPerm (T : Nat) : (allLanes T).Perm (List.range T) :=
  (List.perm_ext_iff_of_nodup (allLanesNodup T) List.nodup_range).mpr
    fun _ => memAllLanes.trans List.mem_range.symm

private theorem sumFlatMap {α β : Type} (xs : List α) (f : α → List β) (count : β → Nat) :
    ((xs.flatMap f).map count).sum = (xs.map fun x => ((f x).map count).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,ih]

/-- Summing nonnegative contributions by lane equals summing by token. -/
theorem sumByLane (T : Nat) (count : Nat → Nat) :
    ((List.finRange 256).map fun lane => ((laneWalk T lane).map count).sum).sum =
      ((List.range T).map count).sum :=
  (sumFlatMap _ _ _).symm.trans (((allLanesPerm T).map count).sum_nat)

theorem countFlagsByLane (T : Nat) (marked : Nat → Bool) :
    ((List.finRange 256).map fun lane =>
      ((laneWalk T lane).map fun i => if marked i then 1 else 0).sum).sum =
      ((List.range T).map fun i => if marked i then 1 else 0).sum :=
  sumByLane T (fun i => if marked i then 1 else 0)

#print axioms uniqueLaneRound
#print axioms laneWalk_eq_bucket
#print axioms allLanesPerm
#print axioms sumByLane
end Q1.OccurrenceDelivery.LayoutSource
