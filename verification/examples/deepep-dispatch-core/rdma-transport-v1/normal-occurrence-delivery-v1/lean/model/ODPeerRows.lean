import ODSpec

/-!
At fixed source NVL peer g the model enumerates two consecutive source
segments. In an output tensor, rank g and rank 8+g can be separated by
seven other source ranks. The exclusive prefix for rank s is the
inclusive recv_gbl_rank_prefix_sum[s-1] or zero at the beginning.
-/
namespace Q1.OccurrenceDelivery.Physical
set_option maxHeartbeats 1700000

/-- A cumulative prefix table for a single destination in one call.
The first argument to before is the number of prior global source ranks. -/
structure Prefix where
  before : Nat → Nat
  start : before 0 = 0
  monotone : ∀ i j, i ≤ j → j ≤ 16 → before i ≤ before j

def Prefix.inclusive (p : Prefix) (rank : Nat) : Nat := p.before (rank+1)

def Prefix.startAt (p : Prefix) (rank : Nat) : Nat :=
  if rank = 0 then 0 else p.inclusive (rank-1)

theorem Prefix.startAt_eq (p : Prefix) (rank : Nat) : p.startAt rank = p.before rank := by
  cases rank with
  | zero => exact p.start.symm
  | succ n => rfl

def Prefix.count (p : Prefix) (rank : Nat) := p.before (rank+1) - p.before rank

/-- The other ranks are needed only through two starts and two sizes. -/
structure Segments where
  first : Nat
  left : Nat
  second : Nat
  right : Nat

def Prefix.atPeer (p : Prefix) (g : Fin 8) : Segments :=
  ⟨p.startAt g.val,p.count g.val,p.startAt (8+g.val),p.count (8+g.val)⟩

def Segments.Valid (s : Segments) (rows : Nat) : Prop :=
  s.first + s.left ≤ s.second ∧ s.second + s.right ≤ rows

theorem Prefix.valid (p : Prefix) (g : Fin 8) : (p.atPeer g).Valid (p.before 16) := by
  have h := p.monotone g.val (g.val+1) (by omega) (by omega)
  have mid := p.monotone (g.val+1) (8+g.val) (by omega) (by omega)
  have h' := p.monotone (8+g.val) (8+g.val+1) (by omega) (by omega)
  have last := p.monotone (8+g.val+1) 16 (by omega) (by omega)
  simp only [Segments.Valid,atPeer,count,startAt_eq]
  omega

namespace Segments

def total (s : Segments) := s.left + s.right

def embed (s : Segments) (j : Nat) :=
  if j < s.left then s.first + j else s.second + (j - s.left)

def recover (s : Segments) (g : Nat) : Option Nat :=
  if s.first ≤ g ∧ g < s.first+s.left then some (g-s.first)
  else if s.second ≤ g ∧ g < s.second+s.right then some (s.left + (g-s.second))
  else none

theorem recover_iff {s : Segments} {rows : Nat} (ok : s.Valid rows) (n j : Nat) :
    s.recover n = some j ↔ j < s.total ∧ n = s.embed j := by
  unfold Valid at ok
  unfold recover embed total
  constructor
  · intro result
    split at result
    · have eq := Option.some.inj result
      split <;> omega
    · split at result
      · have eq := Option.some.inj result
        split <;> omega
      contradiction
  · rintro ⟨lt,pos⟩
    split at pos
    · rw [ite_eq_left (by omega)]
      exact congrArg some (by omega)
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      exact congrArg some (by omega)

theorem roundTrip {s : Segments} {rows : Nat} (ok : s.Valid rows) {j : Nat} (lt : j < s.total) :
    s.recover (s.embed j) = some j :=
  (recover_iff ok _ _).mpr ⟨lt,rfl⟩

theorem fits {s : Segments} {rows : Nat} (ok : s.Valid rows) {j : Nat} (lt : j < s.total) :
    s.embed j < rows := by
  unfold Valid at ok
  unfold total at lt
  unfold embed
  split <;> omega

theorem injective {s : Segments} {rows : Nat} (ok : s.Valid rows)
    {i j : Nat} (hi : i < s.total) (hj : j < s.total) (eq : s.embed i = s.embed j) :
    i = j :=
  Option.some.inj ((roundTrip ok hi).symm.trans
    ((congrArg s.recover eq).trans (roundTrip ok hj)))

/-- No single base shift can cover both occupied segments if another
peer contributed at least one row between them. -/
theorem noSingleBase (s : Segments) (left : 0 < s.left) (right : 0 < s.right)
    (gap : s.first + s.left < s.second) :
    ¬ ∃ base : Nat, ∀ j, j < s.total → s.embed j = base + j := by
  rintro ⟨base,h⟩
  unfold total at h
  have atFirst := h 0 (by omega)
  have atSecond := h s.left (by omega)
  rw [embed,ite_eq_left left] at atFirst
  rw [embed,ite_eq_right (Nat.lt_irrefl _)] at atSecond
  omega

end Segments

/-- Concurrent peers cannot claim the same row of the same prefix table. -/
theorem Prefix.rankUnique (p : Prefix) {s t j : Nat} (hs : s < 16) (ht : t < 16)
    (a : p.before s ≤ j ∧ j < p.before (s+1))
    (b : p.before t ≤ j ∧ j < p.before (t+1)) : s = t := by
  by_cases st : s < t
  · have := p.monotone (s+1) t st (by omega)
    omega
  by_cases ts : t < s
  · have := p.monotone (t+1) s ts (by omega)
    omega
  omega

theorem Prefix.embed_rank (p : Prefix) (g : Fin 8) {j : Nat}
    (lt : j < (p.atPeer g).total) :
    let rank := if j < (p.atPeer g).left then g.val else 8+g.val
    p.before rank ≤ (p.atPeer g).embed j ∧ (p.atPeer g).embed j < p.before (rank+1) := by
  have a := p.monotone g.val (g.val+1) (by omega) (by omega)
  have b := p.monotone (8+g.val) (8+g.val+1) (by omega) (by omega)
  simp only [Segments.embed,Segments.total,atPeer,count,startAt_eq] at lt ⊢
  split <;> omega

theorem Prefix.peerUnique (p : Prefix) (a b : Fin 8) {j k : Nat}
    (left : j < (p.atPeer a).total) (right : k < (p.atPeer b).total)
    (same : (p.atPeer a).embed j = (p.atPeer b).embed k) : a = b ∧ j = k := by
  have la := p.embed_rank a left
  have rb := p.embed_rank b right
  rw [same] at la
  have eq := p.rankUnique (s := if j < (p.atPeer a).left then a.val else 8+a.val)
    (t := if k < (p.atPeer b).left then b.val else 8+b.val) (by split <;> omega)
    (by split <;> omega) la rb
  have ab : a = b := by
    apply Fin.ext
    (repeat' split at eq) <;> omega
  subst b
  exact ⟨rfl,Segments.injective (p.valid a) left right same⟩

end Q1.OccurrenceDelivery.Physical
