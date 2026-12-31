import ODPointerView

/-!
The native key table concatenates two source lists. Only their sizes
are equated to differences in the global prefix. No token is stored in
that prefix. start is the decoded channel offset, used is this source's
selected rank within the channel.
-/
namespace Q1.OccurrenceDelivery.Physical
set_option maxHeartbeats 1800000

def sourceRank (s : Src) (g : Fin 8) : Nat := 8*s.val + g.val

def Across (p : Prefix) (g : Fin 8) (xs ys : List Tok) : Prop :=
  p.count g.val = xs.length ∧ p.count (8+g.val) = ys.length

def Tagged (s : Src) (l : List Tok) := ∀ q ∈ l, q.1 = s

/-- This is a statement about a reached row. The indicated token is
recovered via the key list, not an extra field of the reader log. -/
structure Placement (p : Prefix) (g : Fin 8) (s : Src) (j start used : Nat) : Prop where
  inside : j < (p.atPeer g).total
  slot : start + used < p.count (sourceRank s g)
  row : (p.atPeer g).embed j = p.startAt (sourceRank s g) + start + used
  inverse : p.pick (p.startAt (sourceRank s g) + start + used) = some (g,j)

theorem place {p : Prefix} {g : Fin 8} {xs ys : List Tok} {s : Src} {tok j start used : Nat}
    (sizes : Across p g xs ys) (left : Tagged 0 xs) (right : Tagged 1 ys)
    (entry : (xs ++ ys)[j]? = some (s,tok))
    (position : j = (if s = 0 then 0 else xs.length) + start + used) :
    Placement p g s j start used := by
  have lt := (List.getElem?_eq_some_iff.mp entry).choose
  rw [List.length_append] at lt
  have inside : j < (p.atPeer g).total := by
    simp only [Segments.total,Prefix.atPeer,sizes.1,sizes.2]
    exact lt
  have addr : start + used < p.count (sourceRank s g) ∧
      (p.atPeer g).embed j = p.startAt (sourceRank s g) + start + used := by
    by_cases low : j < xs.length
    · rw [List.getElem?_append_left low] at entry
      have tag : s = 0 := left _ (List.mem_of_getElem? entry)
      subst s
      simp only [Segments.embed,Prefix.atPeer,sourceRank,Fin.val_zero,Nat.mul_zero,
        Nat.zero_add,sizes.1,low,ite_true] at position ⊢
      omega
    · rw [List.getElem?_append_right (Nat.le_of_not_gt low)] at entry
      have tag : s = 1 := right _ (List.mem_of_getElem? entry)
      subst s
      have ne : (1 : Src) ≠ 0 := by decide
      have one : (1 : Src).val = 1 := rfl
      simp only [Segments.embed,Prefix.atPeer,sourceRank,one,Nat.mul_one,
        sizes.1,sizes.2,low,ne,ite_false] at position ⊢
      omega
  exact ⟨inside,addr.1,addr.2,(p.pick_iff _ g j).mpr ⟨inside,addr.2.symm⟩⟩

/-- Nonnegative channel counts in [0,INT_MAX-1] can be encoded
and both unary negations in the CUDA expression fit int32. -/
def PrefixInt (n : Nat) : Prop :=
  -2147483648 ≤ -(n : Int) ∧ -(n : Int) ≤ 2147483647 ∧
  -2147483648 ≤ -(n : Int) - 1 ∧ -(n : Int) - 1 < 0 ∧
  -2147483648 ≤ -(-(n : Int) - 1) ∧ -(-(n : Int) - 1) ≤ 2147483647 ∧
  -(-(n : Int) - 1) - 1 = (n : Int)

theorem prefixInt_iff (n : Nat) : PrefixInt n ↔ n < 2147483647 := by
  unfold PrefixInt
  omega

theorem maxCountBoundary : ¬ PrefixInt 2147483647 ∧ PrefixInt 2147483646 := by
  rw [prefixInt_iff,prefixInt_iff]
  omega

/-- The 96-vector allocation bound at one peer already suffices for
both of its source-local starts and ends. -/
theorem channelWidth {p : Prefix} {g : Fin 8} {xs ys : List Tok}
    (sizes : Across p g xs ys) (bound : (xs ++ ys).length * 96 < 2^32)
    (s : Src) {n : Nat} (inside : n ≤ p.count (sourceRank s g)) :
    PrefixInt n ∧ n ≤ 44739242 := by
  rw [prefixInt_iff]
  rw [List.length_append] at bound
  have two : s = 0 ∨ s = 1 := by
    have r : s.val < 2 := s.isLt
    by_cases eq : s.val = 0
    · exact .inl (Fin.ext eq)
    · exact .inr (Fin.ext (show s.val = 1 by omega))
  rcases two with rfl|rfl
  · simp only [sourceRank, Fin.val_zero, Nat.mul_zero, Nat.zero_add] at inside
    rw [sizes.1] at inside
    omega
  · change n ≤ p.count (8+g.val) at inside
    rw [sizes.2] at inside
    omega

theorem Placement.limits {p : Prefix} {g : Fin 8} {s : Src} {j start used rows : Nat}
    (plan : Placement p g s j start used) (room : p.before 16 ≤ rows)
    (signed : rows < 2147483648) :
    let a := p.startAt (sourceRank s g)
    a ≤ 2147483647 ∧ a + start ≤ 2147483647 ∧ a + start + used < rows ∧
      a + start + used + 1 ≤ 2147483647 ∧ PrefixInt start := by
  have n := Segments.fits (p.valid g) plan.inside
  rw [plan.row] at n
  simp only [prefixInt_iff]
  omega

end Q1.OccurrenceDelivery.Physical
