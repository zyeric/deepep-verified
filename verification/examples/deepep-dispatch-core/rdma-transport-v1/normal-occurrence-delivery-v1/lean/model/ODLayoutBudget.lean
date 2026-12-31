import ODLayoutReduction

/-!
A reader count in the full 16-source job can contain eight different
pairs of Q1 sources. Keep the summed condition distinct from the
bound for one pair and from any fixed queue or sender capacity.
-/
namespace Q1.OccurrenceDelivery.LayoutSource.Budget

abbrev Group := Fin 8
abbrev World := Group → Batch
abbrev Count := Src → Group → Nat

def physicalOrder : List (Src × Group) :=
  (List.finRange 8).map (fun g => (0,g)) ++ (List.finRange 8).map (fun g => (1,g))

theorem rank_order :
    physicalOrder.map (fun p => 8*p.1.val+p.2.val) = List.range 16 ∧
    physicalOrder.length = 16 := by decide +kernel

def total (f : Count) : Nat := (physicalOrder.map fun p => f p.1 p.2).sum
def pair (f : Count) (g : Group) : Nat := f 0 g + f 1 g
def prior (f : Count) (n : Nat) : Nat := ((physicalOrder.take n).map fun p => f p.1 p.2).sum

theorem paired (f : Count) : total f = ((List.finRange 8).map (pair f)).sum := by
  have distribute (gs : List Group) :
      (gs.map (f 0)).sum + (gs.map (f 1)).sum = (gs.map (pair f)).sum := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons,List.sum_cons,pair] at *
      omega
  rw [total,physicalOrder,List.map_append,List.sum_append_nat,List.map_map,List.map_map]
  exact distribute _

theorem part_le (f : Count) (g : Group) (n : Nat) :
    pair f g ≤ total f ∧ prior f n ≤ total f := by
  refine ⟨?_,prefix_le _ _ _⟩
  rw [paired]
  exact member_le (pair f) (List.mem_finRange g)

theorem bounded {f : Count} {limit : Nat} (cap : ∀ s g, f s g ≤ limit) :
    total f ≤ 16*limit := by
  have bound (ps : List (Src × Group)) :
      (ps.map fun p => f p.1 p.2).sum ≤ ps.length * limit := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have one := cap p.1 p.2
      omega
  have step := bound physicalOrder
  rw [rank_order.2] at step
  exact step

def rows (bs : World) (w : Nat) (d : Fin 2) (r : Fin 8) : Count :=
  fun s g => rankRows (bs g) w d r s

def hits (bs : World) (w : Nat) (d : Fin 2) : Count :=
  fun s g => domainRows (bs g) w d s

def appearances (bs : World) (E e : Nat) : Count :=
  fun s g => expertReduction (bs g) E e s

theorem exact_world (bs : World) (w : Nat) :
    (∀ d r, total (rows bs w d r) * 96 < 4294967296) ↔
      ∀ d r, ((List.finRange 8).map (pair (rows bs w d r))).sum ≤ 44739242 := by
  simp only [row_budget,paired]

theorem restrict_pair {bs : World} {w : Nat}
    (all : ∀ d r, total (rows bs w d r) * 96 < 4294967296) (g : Group) :
    ∀ d r, rankRows (bs g) w d r 0 + rankRows (bs g) w d r 1 ≤ 44739242 :=
  fun d r => Nat.le_trans (part_le (rows bs w d r) g 0).1 ((row_budget _).mp (all d r))

theorem aligned {n a : Nat} (positive : 0 < a) (safe : n+a < 2147483648) :
    n+a-1 < 2147483648 ∧ n ≤ ((n+a-1)/a)*a ∧ ((n+a-1)/a)*a < 2147483648 := by
  have product := Nat.div_mul_le_self (n+a-1) a
  have eq := Nat.mod_add_div (n+a-1) a
  have rem := Nat.mod_lt (n+a-1) positive
  rw [Nat.mul_comm a] at eq
  omega

theorem sufficient {bs : World} (len : ∀ g s, (bs g).length s ≤ 2796202)
    (E e : Nat) (d : Fin 2) (r : Fin 8) (g : Group) (n : Nat) :
    total (rows bs (E/16) d r) ≤ 44739232 ∧
    prior (rows bs (E/16) d r) n * 96 < 4294967296 ∧
    pair (hits bs (E/16) d) g * 8 < 2147483648 ∧
    total (appearances bs E e) + 1 < 2147483648 := by
  have rr : total (rows bs (E/16) d r) ≤ 16 * 2796202 :=
    bounded (fun s i => Nat.le_trans (rankRows_bound _ _ _ _ _) (len i s))
  have prev := (part_le (rows bs (E/16) d r) g n).2
  have one (s : Src) : hits bs (E/16) d s g ≤ 2796202 :=
    Nat.le_trans (domainRows_bound _ _ _ _) (len g s)
  have two := Nat.add_le_add (one 0) (one 1)
  have exp : total (appearances bs E e) ≤ 16 * (2796202 * 4) :=
    bounded (fun s i => Nat.le_trans (reduced_bounds (bs i) E d r e s).2.2
      (Nat.mul_le_mul_right 4 (len i s)))
  unfold pair
  omega

#print axioms rank_order
#print axioms paired
#print axioms part_le
#print axioms bounded
#print axioms exact_world
#print axioms restrict_pair
#print axioms aligned
#print axioms sufficient
end Q1.OccurrenceDelivery.LayoutSource.Budget
