import PulseBlocked
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

structure Map where
  s : Shape
  t : Fused.Plan
  d : Fused.LedgerData
  slots : List (List Nat)
  inputs : Trace.Bank
  output : List (Fin 4 → Nat × Nat)
  inverse : List Nat

namespace Map
variable (p : Map)
def src (j : Nat) := ((jobs p.d.measured 0)[j]?.getD (0,0)).1
def q (j : Nat) := ((jobs p.d.measured 0)[j]?.getD (0,0)).2
def dst (j : Nat) := (p.s.row j).target
def back (i : Nat) := p.inverse[i]?.getD 26
def result (i : Nat) := p.output[i]?.getD (fun _ => (0,0))
def sender (a : Fin 2) (i : Nat) := ((p.slots[a.val]?).getD [])[i]?.getD 32
def arg (j : Nat) := p.inputs (p.src j) (p.q j)
def chosen (a : Fin 2) (i : Nat) := i%5 = (if a = 0 then 3 else 0)
instance (a : Fin 2) (i : Nat) : Decidable (chosen a i) := by unfold chosen;infer_instance
def mask (a : Fin 2) (i : Nat) := if chosen a i then 129 else 128
def expected (v : Nat × Nat) :=
  let i := Pack.localize 16 2 v.1
  (i,Pack.filterWeight i v.2)

def side (a : Fin 2) (k : Nat) :=
  let w := p.t.wire a k
  let hs := if a = 0 then p.d.hs0 else p.d.hs1
  hs[2*k]? = some (2*k-2) ∧ hs[2*k+1]? = some (2*k-2) ∧
  100 < w.pack ∧
  (k+1 < 32 → p.t.tail a k + 50 < (p.t.wire a (k+1)).pack ∧
    p.t.head a k < p.t.head a (k+1)) ∧
  (2 ≤ k → p.t.head a (k-2) + 10 < w.pack ∧ w.pack + 20 < p.t.head a (k-1))

def line (j : Nat) :=
  let r := p.s.row j
  let a := p.src j
  let i := p.q j
  let v := p.t.visit a 0 (i/2)
  let k := p.s.own j
  i < 64 ∧ chosen a i ∧ r.token = 128*a.val + (64+i) ∧ r.mask = mask a i ∧
  p.dst j = 13*a.val + i/5 ∧ p.dst j < 26 ∧ p.back (p.dst j) = j ∧
  p.s.seen j = j+1 ∧ p.s.start k = j ∧
  v.work = 10000*p.s.reserve k + 20 ∧ v.report = v.work+1580 ∧
  (Device.log p.d.measured 0)[j]?.map (fun x => (x.ordinal,x.prior,x.post,x.sharedSource,x.sharedBits)) =
    some (j,j%2,(j+1)%2,a.val,r.mask) ∧
  (∀ l, p.s.arg j l = p.arg j l ∧ p.result (p.dst j) l = expected (p.arg j l))

def routeAt (a : Fin 2) (i : Nat) :=
  let v := p.t.visit a 0 (i/2)
  let j := p.back (13*a.val+i/5)
  (chosen a i → j < 26 ∧ p.src j = a ∧ p.q j = i) ∧
  (∀ k, Pack.admissible (p.inputs a i k).1) ∧
  (∀ r : Peer, (mask a i).testBit r.val = decide (r = 7 ∨ (r = 0 ∧ chosen a i))) ∧
  p.sender a i < 2 ∧ v.work+1580 = v.report

def attached (k : Nat) :=
  let b := (p.d.periods[k]?).getD ⟨0,0,0,0,0⟩
  let v := p.t.visit b.source 0 (b.lo/2)
  b.ordinal = k ∧ b.hi = b.upto ∧ b.lo < b.upto ∧ b.upto ≤ min 64 (b.lo+4) ∧ b.lo%2=0 ∧
  v.offer*2+2 = b.upto ∧ v.work = 10000*p.s.reserve k+20 ∧
  p.s.upper k = p.s.start k + ((List.range (b.upto-b.lo)).filter
    (fun m => decide (chosen b.source (b.lo+m)))).length ∧
  (∀ m : Fin 4, b.lo+m.val < b.upto →
    (p.t.visit b.source 0 ((b.lo+m.val)/2)).work = v.work)

instance (a : Fin 2) (k : Nat) : Decidable (p.side a k) := by unfold side;dsimp only;infer_instance
instance (j : Nat) : Decidable (p.line j) := by unfold line;dsimp only;infer_instance
instance (a : Fin 2) (i : Nat) : Decidable (p.routeAt a i) := by unfold routeAt Pack.admissible;dsimp only;infer_instance
instance (k : Nat) : Decidable (p.attached k) := by unfold attached;dsimp only;infer_instance

structure Valid : Prop where
  shape : p.s.Valid
  inputs : p.s.Inputs
  free : p.s.Unblocked
  size : p.s.n = 26
  rank : p.s.dst = 8 ∧ p.s.channel = 1
  fits : Fits p.d.hs0 p.d.ss0 p.d.bs0 ∧ Fits p.d.hs1 p.d.ss1 p.d.bs1
  sides : ∀ a, ∀ k : Fin 32, p.side a k
  visits : ∀ a r, ∀ k : Fin 32, p.t.boundary p.d a r k
  together : ∀ a r, (p.t.visit a r 0).last = (p.t.visit 0 r 0).last
  joined : ∀ j : Fin 26, p.line j
  routes : ∀ a, ∀ i : Fin 64, p.routeAt a i
  count : p.d.periods.length = p.s.m ∧ (jobs p.d.measured 0).length = 26
  periods : ∀ k : Fin p.s.m, p.attached k
  onto : ∀ i : Fin 26, p.back i < 26 ∧ p.dst (p.back i) = i.val
  limit : ∀ j : Fin 26, p.s.done j < 10000
end Map

def retime (q : Shape) (scans : List Scan) (done : List Nat) : Shape :=
  { q with scans, hits := q.hits.zipWith (fun h u => {h with done := u}) done }

def Same (s t : Shape) :=
  s.n = t.n ∧ s.m = t.m ∧
  (∀ k : Fin s.m, s.upper k = t.upper k ∧ s.grant k = t.grant k ∧ s.origin k = t.origin k) ∧
  ∀ j : Fin s.n, s.own j = t.own j ∧ s.seen j = t.seen j ∧
    (s.row j).token = (t.row j).token ∧ (s.row j).target = (t.row j).target ∧
    (s.row j).args = (t.row j).args ∧ (s.row j).mask = (t.row j).mask ∧
    (s.row j).sent = (t.row j).sent ∧ (s.row j).head = (t.row j).head

instance (s t : Shape) : Decidable (Same s t) := by unfold Same;infer_instance
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
