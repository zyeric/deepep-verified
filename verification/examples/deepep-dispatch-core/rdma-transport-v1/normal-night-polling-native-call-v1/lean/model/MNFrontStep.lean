import EAInterval

/-! A lane's pending propagation queue on the native clock. A cursor
names either the initial cut or the post-cut of a strict change. An
advance consumes one queued version. It is charged to an actual read
and can benefit later reads. No completion or fairness assumption. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
open Q1.Progress.Evening (AtRead)
open Q1.Progress.Evening.Interval (floorAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
variable {a : Input} {u : Run a} {w : Word} {l : L} {i j k : Nat} {f : Nat → Nat}

structure NextWrite (u : Run a) (w : Word) (j i k : Nat) : Prop where
  later : j < k
  available : k ≤ i
  higher : w.value (u.cut j) < w.value (u.cut k)
  gap : ∀ t, j ≤ t → t < k → w.value (u.cut t) = w.value (u.cut j)

theorem nextOfPending (h : w.value (u.cut j) < w.value (u.cut i)) :
    ∃ k, NextWrite u w j i k := by
  induction i with
  | zero => exact False.elim (Nat.not_lt_of_ge
      (Q1.Progress.Evening.monotone u w (Nat.zero_le j)) h)
  | succ i ih =>
    by_cases p : w.value (u.cut j) < w.value (u.cut i)
    · obtain ⟨k,b⟩ := ih p
      exact ⟨k,b.later,Nat.le_succ_of_le b.available,b.higher,b.gap⟩
    have lt : j < i+1 := Nat.lt_of_not_ge (fun le =>
      Nat.not_lt_of_ge (Q1.Progress.Evening.monotone u w le) h)
    refine ⟨i+1,lt,Nat.le_refl _,h,?_⟩
    intro t ge less
    exact Nat.le_antisymm (Nat.le_trans (Q1.Progress.Evening.monotone u w (Nat.le_of_lt_succ less))
      (Nat.le_of_not_gt p)) (Q1.Progress.Evening.monotone u w ge)

theorem NextWrite.first (b : NextWrite u w j i k) (t : Nat) (lt : t < k) :
    w.value (u.cut t) < w.value (u.cut k) := by
  by_cases order : j ≤ t
  · rw [b.gap t order lt]
    exact b.higher
  exact Nat.lt_of_le_of_lt (Q1.Progress.Evening.monotone u w (Nat.le_of_lt (Nat.lt_of_not_ge order))) b.higher

theorem NextWrite.unique {q h : Nat} (b : NextWrite u w j i k) (c : NextWrite u w j q h) :
    k = h := by
  by_cases lt : k < h
  · exact False.elim (Nat.ne_of_lt b.higher (c.gap k (Nat.le_of_lt b.later) lt).symm)
  by_cases gt : h < k
  · exact False.elim (Nat.ne_of_lt c.higher (b.gap h (Nat.le_of_lt c.later) gt).symm)
  exact Nat.le_antisymm (Nat.le_of_not_gt gt) (Nat.le_of_not_gt lt)

structure Cursor (u : Run a) (w : Word) (l : L) (f : Nat → Nat) : Prop where
  start : f 0 = 0
  step : ∀ i, f (i+1) = f i ∨
    AtRead u i w l ∧ NextWrite u w (f i) i (f (i+1))

theorem Cursor.past (h : Cursor u w l f) (i : Nat) : f i ≤ i := by
  induction i with
  | zero => exact Nat.le_of_eq h.start
  | succ i ih =>
    rcases h.step i with eq | hit
    · rw [eq]; exact Nat.le_succ_of_le ih
    · exact Nat.le_succ_of_le hit.2.available

theorem Cursor.mono (h : Cursor u w l f) (le : i ≤ j) : f i ≤ f j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rcases h.step j with eq | hit
    · rw [eq]; exact ih
    exact Nat.le_trans ih (Nat.le_of_lt hit.2.later)

theorem Cursor.version (h : Cursor u w l f) (i t : Nat) (lt : t < f i) :
    w.value (u.cut t) < w.value (u.cut (f i)) := by
  induction i with
  | zero => rw [h.start] at lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ i ih =>
    rcases h.step i with eq | hit
    · rw [eq] at lt ⊢
      exact ih lt
    exact hit.2.first t lt

/-- A persistent lower bound on the raw candidate or the acquire
floor. The default (none) path is current, even when not requested. -/
def Admits (u : Run a) (w : Word) (l : L) (f : Nat → Nat) :=
  ∀ i, AtRead u i w l → ∀ x, (u.offer i).sample l = some x →
    w.value (u.cut (f i)) ≤ floorAt (u.state i) (u.site i) w ∨
    w.value (u.cut (f i)) ≤ x

theorem admits_iff (h : Cursor u w l f) : Admits u w l f ↔
    ∀ i, AtRead u i w l → w.value (u.cut (f i)) ≤ u.values i w l := by
  constructor
  · intro pass i read
    have hi := Q1.Progress.Evening.monotone u w (h.past i)
    cases sample : (u.offer i).sample l with
    | none =>
      have current : u.values i w l = w.value (u.cut i) := World.latestLane _ _ _ _ _ sample
      rw [current]
      exact hi
    | some x =>
      have bound := pass i read x sample
      rw [Q1.Progress.Evening.Interval.value read,sample,Q1.Progress.Evening.Interval.clip,Option.getD_some]
      omega
  intro pass i read x sample
  have le := pass i read
  rw [Q1.Progress.Evening.Interval.value read,sample,Q1.Progress.Evening.Interval.clip,Option.getD_some] at le
  omega

#assert_proof_axioms nextOfPending
#assert_proof_axioms NextWrite.first
#assert_proof_axioms NextWrite.unique
#assert_proof_axioms Cursor.past
#assert_proof_axioms Cursor.mono
#assert_proof_axioms Cursor.version
#assert_proof_axioms admits_iff
#print axioms admits_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
