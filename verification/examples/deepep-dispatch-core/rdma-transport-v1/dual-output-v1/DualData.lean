import SparseJoin
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

structure Frame where
  p : Map
  m : Marks
  s : Shape
  inverse : List (List Nat)

namespace Frame
variable (b : Frame)
def hit (j : Nat) := (jobs b.p.d.measured 7)[j]?.getD (0,64)
def src (j : Nat) := (b.hit j).1
def q (j : Nat) := (b.hit j).2
def atWire (a : Fin 2) (i : Nat) := ((b.inverse[a.val]?).getD [])[i]?.getD 128
def rev (a : Fin 2) (i : Nat) :=
  let j := b.atWire a i
  j < 128 ∧ b.src j = a ∧ b.q j = i
def issue (j : Nat) := b.m.clock j
def write (j : Nat) := b.issue j + 5
def seed (a : Nat) := (b.s.row (a-1)).seed
def line (j : Nat) :=
  let a := b.src j
  let i := b.q j
  let r := b.s.row j
  let v := b.p.t.visit a 7 (i/2)
  i < 64 ∧ b.atWire a i = j ∧ r.token = 128*a.val + (64+i) ∧ r.target = r.token ∧
  r.mask = Map.mask a i ∧ (∀ l, b.s.arg j l = b.p.inputs a i l) ∧
  b.s.own j = j/2 ∧ b.s.seen j = max 4 (2*(j/2)+2) ∧
  10000*b.s.reserve (b.s.own j) < b.p.inspectAt a 7 i ∧
  b.p.inspectAt a 7 i + 3 < b.issue j ∧ b.write j + 5 < v.report ∧
  v.report < 10000*b.s.post (b.s.own j) ∧ 100*b.s.tx j ≤ b.write j ∧
  (j+1 < 128 → b.write j + 5 < b.p.inspectAt (b.src (j+1)) 7 (b.q (j+1))) ∧
  100*b.s.rx j (.idx 0) < 100000000

instance (a i) : Decidable (b.rev a i) := by unfold rev;dsimp only;infer_instance
instance (j) : Decidable (b.line j) := by unfold line;dsimp only;infer_instance

structure Valid : Prop where
  sparse : b.p.Valid
  markers : b.m.Valid b.p
  dense : b.s.Valid
  inputs : b.s.Inputs
  dims : b.s.n = 128 ∧ b.s.m = 64 ∧ b.s.channel = 1 ∧ b.s.dst = 15
  fits : ∀ j : Fin 128, b.line j
  covers : ∀ a, ∀ i : Fin 64, b.rev a i

end Frame
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
