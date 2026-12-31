import FusionRdma
import FusionPath
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

-- k indexes *all* publishing scans. A ticket is indexed separately.
structure Scan where
  top : Nat
  grant : Nat
  poll : Nat
  reserve : Nat
  post : Nat
  point : Nat
  deriving Inhabited

structure Hit where
  owner : Nat
  seen : Nat
  seed : Nat
  lo : Nat
  done : Nat
  head : Nat
  token : Nat
  target : Nat
  mask : Nat
  args : List (Nat × Nat)
  sent : Nat
  got : Nat
  pre : Nat
  after : Nat
  refund : Nat
  deriving Inhabited

structure Shape where
  dst : Nat
  channel : Nat
  scans : List Scan
  hits : List Hit

namespace Shape
variable (s : Shape)
def m := s.scans.length
def n := s.hits.length
def atK (k : Nat) := s.scans[k]?.getD default
def row (j : Nat) := s.hits[j]?.getD default
def upper (k : Nat) := (s.atK k).top
def start (k : Nat) := if k = 0 then 0 else s.upper (k-1)
def prev (k : Nat) := if k = 0 then 0 else (s.atK (k-1)).grant
def own (j : Nat) := (s.row j).owner
def seen (j : Nat) := (s.row j).seen
def done (j : Nat) := (s.row j).done
def grant (k : Nat) := (s.atK k).grant
def needHead (k : Nat) := s.prev k + 2 < s.start k
def origin (k : Nat) := (s.atK k).poll
def reserve (k : Nat) := (s.atK k).reserve
def post (k : Nat) := (s.atK k).post
def point (k : Nat) := (s.atK k).point
def paid (a : Nat) := 0 < a ∧ a ≤ s.n ∧ s.seen (a-1) = a
def ack (a : Nat) := s.done (a-1)
def choice (a k : Nat) := k < s.m ∧ s.upper k = a
def eligible (a k : Nat) := k < s.m ∧ s.upper k = a ∧ s.grant k < a
instance (a k : Nat) : Decidable (s.eligible a k) := by unfold eligible;infer_instance
def Picks (f : Nat → Nat) := ∀ a, s.paid a → s.eligible a (f a)
instance (k : Nat) : Decidable (s.needHead k) := by unfold needHead;infer_instance
instance (a : Nat) : Decidable (s.paid a) := by unfold paid;infer_instance
instance (a k : Nat) : Decidable (s.choice a k) := by unfold choice;infer_instance

-- Times are certificates of feasible cuts, not measurements. One
-- optional point is needed for each eligible source. A grant
-- paid by the very batch being observed cannot fund that source.
def scanOK (k : Nat) :=
  let g := s.grant k
  let u := s.upper k
  let p := s.origin k
  s.start k ≤ u ∧ u ≤ s.start k + 2 ∧ u ≤ s.n ∧
  0 < s.reserve k ∧ s.reserve k < s.post k ∧
  (k > 0 → s.post (k-1) < s.reserve k) ∧
  (k+1 = s.m → u = s.n) ∧
  g ≤ s.start k ∧ s.start k ≤ g + 2 ∧
  (if s.needHead k then p = k ∧ s.paid g ∧ g < s.n ∧
      s.ack g < s.reserve k ∧ s.reserve k < s.ack (s.seen g)
   else g = s.prev k ∧ (k > 0 → p = s.origin (k-1))) ∧
  (g > 0 → p ≤ k ∧ s.needHead p ∧ s.grant p = g) ∧
  (s.needHead k → s.start k < s.n ∧ s.origin (s.own (s.start k)) = k ∧
    (s.row (s.start k)).head = g) ∧
  (s.paid u → g < u → s.post k < s.point k ∧ (k+1 < s.m → s.point k < s.post (k+1)) ∧
    s.point k < s.ack u ∧
    (let j := (s.row (u-1)).lo
     j > 0 → s.ack j < s.point k))

def hitOK (j : Nat) :=
  let b := s.own j
  let a := s.seen j
  let r := s.row j
  b < s.m ∧ s.start b ≤ j ∧ j < s.upper b ∧
  j < a ∧ a ≤ j+4 ∧ s.paid a ∧ s.eligible a r.seed ∧
  s.done j = s.ack a ∧
  (j > 0 → s.seen (j-1) ≤ a ∧ (s.seen (j-1) < a → s.seen (j-1) = j ∧ s.ack j < s.ack a)) ∧
  (s.row (a-1)).lo ≤ j ∧ ((s.row (a-1)).lo = 0 ∨ s.paid (s.row (a-1)).lo) ∧
  (j > 0 → s.seen (j-1) < a → (s.row (a-1)).lo = j) ∧
  r.token < 256 ∧ r.sent = 0x3f001080 + 1024*(r.token/128) + r.token%128 ∧
  r.head = s.grant b ∧ r.sent = r.got ∧ r.pre = j%2 ∧ r.after = (j+1)%2 ∧
  r.refund = (if j+1 = a then (if a = s.n then 9 else 10) else 0)

instance (k : Nat) : Decidable (s.scanOK k) := by unfold scanOK;dsimp only;infer_instance
instance (j : Nat) : Decidable (s.hitOK j) := by unfold hitOK;dsimp only;infer_instance

structure Valid : Prop where
  scans : ∀ k : Fin s.m, s.scanOK k
  hits : ∀ j : Fin s.n, s.hitOK j

end Shape

inductive Every (p : Shape → Prop) : List Shape → Prop where
  | nil : Every p []
  | cons {s ss} : p s → Every p ss → Every p (s::ss)

theorem Every.atMember {p : Shape → Prop} {ss : List Shape} (h : Every p ss) :
    ∀ s ∈ ss, p s := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro t mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact head
    · exact ih t tail

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
