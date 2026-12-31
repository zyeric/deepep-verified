import ODLayoutSchedule
import ODLayoutRows
import ODLayoutExpert

/-!
Arithmetic reductions in layout.cu. Each counter starts at zero and
adds one term at a time. The block result reads each of the 256 lanes
once. The source-level barrier and the machine arithmetic are separate.
-/
namespace Q1.OccurrenceDelivery.LayoutSource

def laneSum (T : Nat) (f : Nat → Nat) (lane : Fin 256) : Nat :=
  ((laneWalk T lane).map f).sum

def reduced (T : Nat) (f : Nat → Nat) : Nat :=
  ((List.finRange 256).map (laneSum T f)).sum

theorem increments {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun c x => c + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem fold_reduction (T : Nat) (f : Nat → Nat) :
    (List.finRange 256).foldl (fun c lane =>
      c + (laneWalk T lane).foldl (fun v t => v + f t) 0) 0 =
      ((List.range T).map f).sum := by
  simp only [increments,Nat.zero_add]
  exact sumByLane T f

theorem reduced_range (T : Nat) (f : Nat → Nat) :
    reduced T f = ((List.range T).map f).sum :=
  sumByLane T f

theorem sumFlags {α : Type} (xs : List α) (mark : α → Bool) :
    (xs.map (fun x => if mark x then 1 else 0)).sum = (xs.filter mark).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hit : mark x <;> simp [hit,ih,Nat.add_comm]

def rankReduction (b : Batch) (w : Nat) (d : Fin 2) (r : Fin 8) (s : Src) : Nat :=
  reduced (b.length s) (fun t => if flag d w (b.idx (s,t)) r then 1 else 0)

def domainReduction (b : Batch) (w : Nat) (d : Fin 2) (s : Src) : Nat :=
  reduced (b.length s) (fun t => if decide (0 < domainCount d w (b.idx (s,t))) then 1 else 0)

def expertReduction (b : Batch) (total e : Nat) (s : Src) : Nat :=
  reduced (b.length s) (fun t => expertCount total (b.idx (s,t)) e)

theorem rank_reduction (b : Batch) (w : Nat) (d : Fin 2) (r : Fin 8) (s : Src) :
    rankReduction b w d r s = rankRows b w d r s := by
  rw [rankReduction,reduced_range]
  exact sumFlags (List.range (b.length s)) (fun t => flag d w (b.idx (s,t)) r)

theorem domain_reduction (b : Batch) (w : Nat) (d : Fin 2) (s : Src) :
    domainReduction b w d s = domainRows b w d s := by
  rw [domainReduction,reduced_range]
  exact sumFlags (List.range (b.length s)) (fun t => decide (0 < domainCount d w (b.idx (s,t))))

theorem expert_reduction {b : Batch} {total e : Nat} (ok : Legal b)
    (lt : e < total) (small : total ≤ 2147483648) (s : Src) :
    expertReduction b total e s =
      ((List.range (b.length s)).map (fun t =>
        ((List.finRange 4).filter fun k => decide (b.idx (s,t) k = e)).length)).sum := by
  rw [expertReduction,reduced_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t mem
  exact expertCount_value lt small (fun k => (ok (s,t) (List.mem_range.mp mem) k).1)

theorem sum_limit {T m : Nat} {f : Nat → Nat} (bounded : ∀ t, f t ≤ m) :
    reduced T f ≤ T * m := by
  rw [reduced_range]
  induction T with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append_nat,Nat.succ_mul]
    simpa only [List.map_singleton,List.sum_singleton] using Nat.add_le_add ih (bounded n)

theorem prefix_le {α : Type} (xs : List α) (f : α → Nat) (i : Nat) :
    ((xs.take i).map f).sum ≤ (xs.map f).sum := by
  have eq := congrArg (fun ys => (ys.map f).sum) (List.take_append_drop i xs)
  simp only [List.map_append,List.sum_append_nat] at eq
  omega

theorem member_le {α : Type} {xs : List α} {x : α} (f : α → Nat) (mem : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with eq | inside
    · rw [eq]; omega
    · have h := ih inside
      omega

/-- Both the thread accumulator and block accumulator stay below the
same final nonnegative count. -/
theorem running_le (T : Nat) (f : Nat → Nat) (lane : Fin 256) (i j : Nat) :
    (((laneWalk T lane).take i).map f).sum ≤ reduced T f ∧
      (((List.finRange 256).take j).map (laneSum T f)).sum ≤ reduced T f :=
  ⟨Nat.le_trans (prefix_le _ _ _) (member_le (laneSum T f) (List.mem_finRange lane)),
    prefix_le _ _ _⟩

theorem reduced_bounds (b : Batch) (total : Nat) (d : Fin 2) (r : Fin 8) (e : Nat) (s : Src) :
    rankReduction b (total/16) d r s ≤ b.length s ∧
    domainReduction b (total/16) d s ≤ b.length s ∧
    expertReduction b total e s ≤ b.length s * 4 := by
  rw [rank_reduction,domain_reduction]
  exact ⟨rankRows_bound _ _ _ _ _,domainRows_bound _ _ _ _,
    sum_limit (fun t => expertCount_bound total (b.idx (s,t)) e)⟩

#print axioms fold_reduction
#print axioms reduced_range
#print axioms rank_reduction
#print axioms domain_reduction
#print axioms expert_reduction
#print axioms running_le
#print axioms reduced_bounds
end Q1.OccurrenceDelivery.LayoutSource
