import ParamSafe

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace CommVerify.DeepEP.Normal.Safe.Credit
open Chain

-- The index set can be a dependent sum of two FIFO histories, a range of
-- input-derived output rows, or any other exact enumeration of the keys.
-- No choice of representative and no equality of queue orders is needed.
abbrev Key := D × Nat

def before (u v : Key) := u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)

structure Layout (ι : Type) where
  size : Nat
  key : ι → Key
  row : ι → Nat
  range : ∀ n, n < size ↔ ∃ i, row i = n
  unique : ∀ i j, key i = key j → i = j
  ordered : ∀ i j, before (key i) (key j) → row i < row j

namespace Layout
variable {ι κ : Type} {u : Layout ι} {v : Layout κ}

theorem less (u : Layout ι) (i j : ι) (lt : u.row i < u.row j) :
    before (u.key i) (u.key j) := by
  by_cases eq : u.key i = u.key j
  · have h := u.unique i j eq
    subst j
    omega
  have no : ¬before (u.key j) (u.key i) := fun h => (Nat.not_lt_of_ge (Nat.le_of_lt lt)) (u.ordered j i h)
  rcases Nat.lt_trichotomy (u.key i).1.val (u.key j).1.val with h | h | h
  · exact .inl h
  · have he := Fin.ext h
    right
    refine ⟨he,?_⟩
    rcases Nat.lt_trichotomy (u.key i).2 (u.key j).2 with p | p | p
    · exact p
    · exact False.elim (eq (Prod.ext he p))
    · exact False.elim (no (.inr ⟨he.symm,p⟩))
  · exact False.elim (no (.inl h))

def embeds (u : Layout ι) (v : Layout κ) := ∀ i, ∃ j, v.key j = u.key i

theorem lower (e : u.embeds v) (i : ι) (j : κ) (same : u.key i = v.key j) :
    u.row i ≤ v.row j := by
  suffices ∀ n i j, u.row i = n → u.key i = v.key j → n ≤ v.row j by
    exact this _ i j rfl same
  intro n
  induction n with
  | zero => intro i j _ _; exact Nat.zero_le _
  | succ n ih =>
    intro i j atRow eq
    have endRow := (u.range _).mpr ⟨i,atRow⟩
    obtain ⟨k,hk⟩ := (u.range n).mp (by omega)
    obtain ⟨l,hl⟩ := e k
    have lt := u.less k i (by omega)
    rw [eq,← hl] at lt
    have := v.ordered l j lt
    have := ih k l hk hl.symm
    omega

theorem fits (e : u.embeds v) : u.size ≤ v.size := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨i,hi⟩ := (u.range v.size).mp (by omega)
  obtain ⟨j,hj⟩ := e i
  have := lower e i j hj.symm
  have := (v.range _).mpr ⟨j,rfl⟩
  omega

end Layout

variable {a b : Plan}

theorem keyUnique (a : Plan) {r : Reader} (i j : a.Event r) (eq : a.key i = a.key j) : i = j := by
  obtain ⟨k,_,unique⟩ := (a.once r _ _).mp (a.origin j).1
  exact (unique i eq).trans (unique j rfl).symm

def layout (a : Plan) (r : Reader) : Layout (a.Event r) :=
  ⟨a.size r,a.key,a.row,a.range r,keyUnique a,a.ordered⟩

-- There is deliberately no common cut, channel history, or sample. Different
-- plans may even have different numbers of completely unrouted tokens.
def SameRouting (a b : Plan) := ∀ r s t, a.wants r s t ↔ b.wants r s t

namespace SameRouting
theorem symm (h : SameRouting a b) : SameRouting b a := fun r s t => (h r s t).symm

theorem embeds (h : SameRouting a b) (r : Reader) : (layout a r).embeds (layout b r) := by
  intro i
  obtain ⟨j,e,_⟩ := (b.once r _ _).mp ((h r _ _).mp (a.origin i).1)
  exact ⟨j,e⟩

theorem size (h : SameRouting a b) (r : Reader) : a.size r = b.size r :=
  Nat.le_antisymm (Layout.fits (h.embeds r)) (Layout.fits (h.symm.embeds r))

theorem row (h : SameRouting a b) {r : Reader} (i : a.Event r) (j : b.Event r)
    (eq : a.key i = b.key j) : a.row i = b.row j :=
  Nat.le_antisymm (Layout.lower (h.embeds r) i j eq)
    (Layout.lower (h.symm.embeds r) j i eq.symm)

theorem event (h : SameRouting a b) {r : Reader} (i : a.Event r) :
    ∃ j : b.Event r, b.key j = a.key i ∧ b.row j = a.row i ∧ ∀ k, b.key k = a.key i → k = j := by
  obtain ⟨j,e,u⟩ := (b.once r _ _).mp ((h r _ _).mp (a.origin i).1)
  exact ⟨j,e,(h.row i j e.symm).symm,u⟩

theorem key (h : SameRouting a b) {r : Reader} (i : a.Event r) (j : b.Event r)
    (eq : a.row i = b.row j) : a.key i = b.key j := by
  obtain ⟨k,ek,rk,_⟩ := h.event i
  have := b.disjoint k j (rk.trans eq)
  subst k
  exact ek.symm

theorem fetch (h : SameRouting a b)
    (data : ∀ r s t f, a.wants r s t → Q.spec (a.input r) s t f = Q.spec (b.input r) s t f)
    (x : Execution a) (y : Execution b) {r : Reader} (i : a.Event r) (j : b.Event r)
    (eq : a.row i = b.row j) (f : F) :
    ((x.run i.1).e r).readValue (.fetch i.2 f) = ((y.run j.1).e r).readValue (.fetch j.2 f) := by
  have left := (((safety x).output i.1 r i.2).2.2.2 f).2
  have right := (((safety y).output j.1 r j.2).2.2.2 f).2
  refine left.trans (Eq.trans ?_ right.symm)
  have e := data _ _ _ f (a.origin i).1
  exact e.trans (congrArg (fun k : Key => Q.spec (b.input r) k.1 k.2 f) (h.key i j eq))
end SameRouting

#assert_proof_axioms Layout.lower
#assert_proof_axioms SameRouting.size
#assert_proof_axioms SameRouting.row
#assert_proof_axioms SameRouting.event
#assert_proof_axioms SameRouting.fetch
end CommVerify.DeepEP.Normal.Safe.Credit
