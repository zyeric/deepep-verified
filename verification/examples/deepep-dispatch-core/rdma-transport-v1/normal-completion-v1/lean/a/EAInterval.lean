import EAQueue

/-! Exactly which effective interval values are not historical? A lower
or upper bound alone cannot rule out a skipped integer. -/
namespace Q1.Progress.Evening.Interval
variable {a : Input} {u : Run a} {i j n : Nat} {w : Word} {k : L}

def floorAt (x : World) (s : Site) (w : Word) : Nat :=
  match s,w with
  | .run d r,.published _ source => ((x.endp d r).owner.rdmaTail source)
  | .receive d r,.nvlTail .. => (x.ports d r).done
  | _,_ => 0

def clip (high low : Nat) (offer : Option Nat) :=
  min high (max low (offer.getD high))

theorem normal (x : World) (s : Site) (w : Word) (hi a : Nat) :
    (match s,w with
    | .run d r,.published _ source => min hi (max ((x.endp d r).owner.rdmaTail source) (min a hi))
    | .receive d r,.nvlTail .. => min hi (max (x.ports d r).done (min a hi))
    | _,_ => min a hi) = min hi (max (floorAt x s w) a) := by
  cases s <;> cases w <;> simp [floorAt,Nat.min_comm] <;> omega

theorem value (ask : AtRead u i w k) :
    u.values i w k = clip (w.value (u.cut i)) (floorAt (u.state i) (u.site i) w)
      ((u.offer i).sample k) := by
  unfold AtRead Run.site at ask
  simp only [Run.values,World.values,ite_eq_left ask,clip]
  exact normal _ _ _ _ _

theorem fixed (x upper lower : Nat) :
    clip upper lower (some x) = x ↔ min lower upper ≤ x ∧ x ≤ upper := by
  simp only [clip,Option.getD_some]
  omega

def Skipped (u : Run a) (i : Nat) (w : Word) (k : L) (j : Nat) :=
  j < i ∧ w.value (u.cut j) < u.values i w k ∧
    u.values i w k < w.value (u.cut (j+1))

theorem search (u : Run a) (w : Word) (x : Nat)
    (lo : w.value (u.cut 0) ≤ x) (hi : x ≤ w.value (u.cut i))
    (away : ∀ j, j ≤ i → w.value (u.cut j) ≠ x) :
    ∃ j, j < i ∧ w.value (u.cut j) < x ∧ x < w.value (u.cut (j+1)) := by
  induction i with
  | zero => exact False.elim (away 0 (Nat.le_refl _) (Nat.le_antisymm lo hi))
  | succ i ih =>
    by_cases le : x ≤ w.value (u.cut i)
    · obtain ⟨j,lt,a1,a2⟩ := ih le (fun t ht => away t (Nat.le_succ_of_le ht))
      exact ⟨j,Nat.lt_succ_of_lt lt,a1,a2⟩
    exact ⟨i,Nat.lt_succ_self _,Nat.lt_of_not_ge le,
      Nat.lt_of_le_of_ne hi (Ne.symm (away _ (Nat.le_refl _)))⟩

theorem zero (a : Input) (w : Word) : w.value ((World.initial a).cut a) = 0 := by
  cases w <;> rfl

theorem upper (u : Run a) (i : Nat) (w : Word) (k : L) :
    u.values i w k ≤ w.value (u.cut i) := by
  by_cases ask : AtRead u i w k
  · rw [value ask,clip]; exact Nat.min_le_left _ _
  · exact Nat.le_of_eq (unused ask)

theorem absent_iff (cold : u.state 0 = World.initial a) (i) (w : Word) (k : L) :
    ¬Origin u i w k ↔ ∃ j, Skipped u i w k j := by
  constructor
  · intro absent
    exact search u w (u.values i w k)
      (by rw [Run.cut,cold,zero];exact Nat.zero_le _) (upper u i w k)
      (fun t ht eq => absent ⟨t,ht,eq⟩)
  · rintro ⟨j,_,below,above⟩ ⟨m,_,eq⟩
    by_cases left : m ≤ j
    · exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (monotone u w left) below) eq
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le above (monotone u w (Nat.lt_of_not_ge left))) eq.symm

theorem unique (p : Skipped u i w k j) (q : Skipped u i w k n) : j = n := by
  have earliest {j n} (x : Skipped u i w k j) (y : Skipped u i w k n) : n ≤ j :=
    Nat.le_of_not_gt (fun lt => Nat.not_lt_of_le (monotone u w lt)
      (Nat.lt_trans y.2.1 x.2.2))
  exact Nat.le_antisymm (earliest q p) (earliest p q)

#assert_proof_axioms value
#assert_proof_axioms fixed
#assert_proof_axioms absent_iff
#assert_proof_axioms unique
end Q1.Progress.Evening.Interval
