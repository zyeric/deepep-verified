import ParamResult
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

namespace Q
-- One destination allocation. Each source rank contributes one interval
-- per channel. Empty intervals may repeat the same base many times.
structure Segment where
  sample : Sample
  side : D
namespace Segment
variable (b : Segment)
abbrev queue := b.sample.record.q
def lo := b.queue.base b.side
def hi := b.lo + (b.queue.targets b.side).length
def has (row : Nat) := b.lo ≤ row ∧ row < b.hi
instance (i : Nat) : Decidable (b.has i) := by unfold has;infer_instance

theorem addresses (h : b.sample.check) (row : Nat) :
    b.has row ↔ ∃ j : b.queue.I, b.queue.src j = b.side ∧ b.queue.row j = row ∧
      ∀ i : b.queue.I, b.queue.row i = row → i=j := by
  have v := (Record.valid h.1).route
  constructor
  · intro inRange
    unfold has hi lo at inRange
    have pos : row - b.queue.base b.side < (b.queue.targets b.side).length := by omega
    rw [← v.enough] at pos
    obtain ⟨i,lt,s,t⟩ := locate _ _ _ _ pos
    let j : b.queue.I := ⟨i,lt⟩
    have side : b.queue.src j = b.side := Fin.ext s
    have ord : b.queue.ordinal j = row-b.queue.base b.side := by
      unfold Route.ordinal
      rw [show b.queue.domain j = b.side.val from s];exact t
    have eq : b.queue.row j = row := by unfold Route.row;rw [side,ord];omega
    exact ⟨j,side,eq,fun k e => v.disjoint k j (e.trans eq.symm)⟩
  · rintro ⟨j,side,rfl,_⟩
    have bound := v.bound j
    unfold has hi lo Route.row
    rw [side] at bound ⊢
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left bound _⟩

def fits (limit : Nat) : Nat → List Segment → Bool
  | start,[] => start == limit
  | start,b::bs => (b.lo == start) && fits limit b.hi bs

def uses (row : Nat) : List Segment → Nat
  | [] => 0
  | b::bs => (if b.has row then 1 else 0) + uses row bs

theorem unique (limit row start : Nat) (bs : List Segment) (p : fits limit start bs = true) :
    start ≤ limit ∧ uses row bs = if start ≤ row ∧ row < limit then 1 else 0 := by
  induction bs generalizing start with
  | nil => simp [fits] at p;subst start;simp [uses]
  | cons x xs ih =>
    simp [fits] at p
    obtain ⟨le,eq⟩ := ih _ p.2
    rw [uses,eq]
    have lt : x.lo ≤ x.hi := Nat.le_add_right _ _
    have := p.1
    unfold has
    split <;> split <;> split <;> omega
end Segment
-- The measured builds reserve two slots before a scan. All hits of
-- a single scan must derive from the same RDMA domain.
def sameDomain (q : Q) :=
  ∀ k : q.Scan, q.top k = q.beginAt k + 2 →
    q.src (q.beginAt k) = q.src (q.beginAt k+1)
instance (q : Q) : Decidable q.sameDomain := by unfold sameDomain;infer_instance

theorem singleSource {a : Sample} (v : a.check) (width : a.credit.chunk=2)
    (one : a.record.q.sameDomain) (k : a.record.q.Scan) (i j : a.record.q.I)
    (x : a.record.q.contains k i) (y : a.record.q.contains k j) :
    a.record.q.src i = a.record.q.src j := by
  have b := (v.2.2.2.2.2 k).2.2.2.1
  obtain ⟨xi,zi⟩ := x
  obtain ⟨xj,zj⟩ := y
  by_cases eq : i.val=j.val
  · rw [eq]
  have he := one k (by omega)
  rcases show i.val=a.record.q.beginAt k ∨ i.val=a.record.q.beginAt k+1 by omega with r|r <;>
    rcases show j.val=a.record.q.beginAt k ∨ j.val=a.record.q.beginAt k+1 by omega with t|t <;>
      rw [r,t] <;> first | rfl | exact he | exact he.symm

#assert_proof_axioms singleSource
#assert_proof_axioms Segment.unique
#assert_proof_axioms Segment.addresses
end Q
end CommVerify.DeepEP.Normal
