import SparseTiles
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

-- Two classes of lane-zero counter increments, projected
-- as order points. Other increments can lie between consecutive IDs.
structure Marks where
  points : List (Nat × Nat)
  order : List Nat
  rank : List Nat

namespace Marks
variable (m : Marks)
def serial (i : Nat) := (m.points[i]?.getD (0,0)).1
def clock (i : Nat) := (m.points[i]?.getD (0,0)).2
def atRank (r : Nat) := m.order[r]?.getD 154
def pos (i : Nat) := m.rank[i]?.getD 154
def point (i : Nat) : Event := .aux (.cut (m.clock i) (2000+i))
def dense (i : Nat) := m.point i
def sparse (i : Nat) := m.point (128+i)

def sorted (r : Nat) :=
  let i := m.atRank r
  let j := m.atRank (r+1)
  i < 154 ∧ m.pos i = r ∧
    (r+1 < 154 → m.serial i < m.serial j ∧ m.clock i < m.clock j)

def pushed (p : Map) (i : Nat) :=
  let hit := (jobs p.d.measured 7)[i]?.getD (0,0)
  let v := p.t.visit hit.1 7 (hit.2/2)
  hit.2 < 64 ∧ p.inspectAt hit.1 7 hit.2 < m.clock i ∧ m.clock i < v.report ∧
    (i+1 < 128 → m.clock i < m.clock (i+1))

def allow (s : Shape) (a k : Nat) :=
  10000*s.point k + 51 < m.clock (128+(a-1))

def Compatible (s : Shape) (f : Nat → Nat) :=
  s.Picks f ∧ ∀ a, s.paid a → m.allow s a (f a)

def pulled (p : Map) (j : Nat) :=
  m.allow p.s (j+1) (p.s.row j).seed ∧
    m.clock (128+j) < p.beginAt true j

instance (r : Nat) : Decidable (m.sorted r) := by unfold sorted;dsimp only;infer_instance
instance (p : Map) (i : Nat) : Decidable (m.pushed p i) := by unfold pushed;dsimp only;infer_instance
instance (p : Map) (j : Nat) : Decidable (m.pulled p j) := by unfold pulled allow;infer_instance

structure Valid (p : Map) : Prop where
  size : m.points.length = 154 ∧ m.order.length = 154 ∧ m.rank.length = 154
  sorted : ∀ r : Fin 154, m.sorted r
  indexed : ∀ i : Fin 154, m.pos i < 154 ∧ m.atRank (m.pos i) = i.val
  dense : ∀ i : Fin 128, m.pushed p i
  sparse : ∀ j : Fin 26, m.pulled p j

def Aligned (p : Map) (X : Execution Event Nat) :=
  (∀ i j, i < 154 → j < 154 →
    (m.serial i < m.serial j ↔ X.cause (m.point i) (m.point j))) ∧
  (∀ i, i < 128 → let hit := (jobs p.d.measured 7)[i]?.getD (0,0)
    let v := p.t.visit hit.1 7 (hit.2/2)
    X.cause (.aux (.read (.wire hit.1 (Use.header 0 1).col) hit.2
      (p.inspectAt hit.1 7 hit.2) 7)) (m.dense i) ∧
    X.cause (m.dense i) (.aux (.write (.report hit.1 7) v.doneAt))) ∧
  ∀ j, j < 26 →
    X.cause (.nvl (.see (j+1))) (m.sparse j) ∧
    (∀ l b, X.cause (.nvl (.load j (.header l b))) (m.sparse j)) ∧
    (∃ u, X.cause (.nvl (.load j (.header 0 0))) u ∧ X.cause u (m.sparse j)) ∧
    X.cause (m.sparse j) (p.notice true j)

end Marks
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
