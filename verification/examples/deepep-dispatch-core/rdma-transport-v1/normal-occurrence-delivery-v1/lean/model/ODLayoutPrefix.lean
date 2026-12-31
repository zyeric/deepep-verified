import ODLayoutBudget

/-!
Iteration order of the global receive counter in internode.cu. The value
at rank i is the running sum *through* i. before i sums the earlier ranks.
Only natural counts for one destination reader enter this arithmetic.
-/
namespace Q1.OccurrenceDelivery.LayoutSource.Budget

def rank (s : Src) (g : Group) : Nat := 8*s.val+g.val

theorem rank_bound (s : Src) (g : Group) : rank s g < 16 := by
  unfold rank
  omega

theorem rank_decode (s : Src) (g : Group) :
    rank s g / 8 = s.val ∧ rank s g % 8 = g.val := by
  unfold rank
  omega

def sourceAt (i : Fin 16) : Src := ⟨i.val/8,by omega⟩
def groupAt (i : Fin 16) : Group := ⟨i.val%8,by omega⟩

theorem rank_encode (i : Fin 16) : rank (sourceAt i) (groupAt i) = i.val := by
  unfold rank sourceAt groupAt
  simp only
  omega

theorem order_at (s : Src) (g : Group) :
    physicalOrder[rank s g]'(by rw [rank_order.2]; exact rank_bound s g) = (s,g) := by
  have exactRow : ∀ a : Src, ∀ b : Group,
      physicalOrder[rank a b]'(by rw [rank_order.2]; exact rank_bound a b) = (a,b) := by
    decide +kernel
  exact exactRow s g

theorem prior_zero (f : Count) : prior f 0 = 0 := rfl

theorem prior_mono (f : Count) (i j : Nat) (le : i ≤ j) : prior f i ≤ prior f j := by
  have h := prefix_le (physicalOrder.take j) (fun p => f p.1 p.2) i
  rw [List.take_take,Nat.min_eq_left le] at h
  exact h

theorem prior_all (f : Count) : prior f 16 = total f := by
  rw [prior,List.take_of_length_le (Nat.le_of_eq rank_order.2)]
  rfl

theorem prior_step (f : Count) (s : Src) (g : Group) :
    prior f (8*s.val+g.val+1) = prior f (8*s.val+g.val) + f s g := by
  have lt : rank s g < physicalOrder.length := by rw [rank_order.2]; exact rank_bound s g
  change prior f (rank s g+1) = prior f (rank s g) + f s g
  rw [prior,prior,List.take_succ_eq_append_getElem lt,order_at,List.map_append,
    List.sum_append_nat,List.map_singleton,List.sum_singleton]

theorem prior_count (f : Count) (s : Src) (g : Group) :
    prior f (8*s.val+g.val+1) - prior f (8*s.val+g.val) = f s g := by
  rw [prior_step,Nat.add_sub_cancel_left]

/-- A direct rendering of the linear loop using the quotient and remainder
of i. Supplied column values still have to be from the right call. -/
def readColumn (f : Count) (i : Nat) : Nat :=
  if live : i < 16 then f (sourceAt ⟨i,live⟩) (groupAt ⟨i,live⟩) else 0

def loop (f : Count) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + readColumn f i) 0

theorem loop_eq (f : Count) (n : Nat) (within : n ≤ 16) : loop f n = prior f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have live : n < 16 := within
    have step := prior_step f (sourceAt ⟨n,live⟩) (groupAt ⟨n,live⟩)
    change prior f (rank (sourceAt ⟨n,live⟩) (groupAt ⟨n,live⟩)+1) =
      prior f (rank (sourceAt ⟨n,live⟩) (groupAt ⟨n,live⟩)) + _ at step
    rw [rank_encode] at step
    have prev := ih (by omega)
    unfold loop at prev ⊢
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,prev,readColumn,dite_eq_left live]
    exact step.symm

theorem inclusive (f : Count) (s : Src) (g : Group) :
    loop f (rank s g+1) = prior f (rank s g) + f s g := by
  rw [loop_eq f _ (rank_bound s g)]
  exact prior_step f s g

theorem pair_sum_le {f : Count} {limit : Nat} (room : ∀ g, pair f g ≤ limit) :
    total f ≤ 8*limit := by
  have aux (gs : List Group) : (gs.map (pair f)).sum ≤ gs.length * limit := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have one := room g
      omega
  rw [paired]
  simpa using aux (List.finRange 8)

theorem pair_safe {f : Count} (room : ∀ g, pair f g * 96 < 4294967296) (n : Nat) :
    prior f n ≤ total f ∧ total f ≤ 357913936 ∧ prior f n + 1 < 2147483648 := by
  have a := (part_le f 0 n).2
  have b := pair_sum_le (fun g => (row_budget _).mp (room g))
  omega

#print axioms rank_decode
#print axioms rank_encode
#print axioms order_at
#print axioms prior_mono
#print axioms prior_all
#print axioms prior_step
#print axioms prior_count
#print axioms loop_eq
#print axioms inclusive
#print axioms pair_sum_le
#print axioms pair_safe
end Q1.OccurrenceDelivery.LayoutSource.Budget
