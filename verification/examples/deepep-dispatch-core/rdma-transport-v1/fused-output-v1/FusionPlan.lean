import LedgerCore
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

-- One row per NVL publication and one per source publication. Times are
-- witnesses, in arbitrary units. All comparisons use the same clock.
structure BatchTime where
  reserve : Nat
  send : Nat
  recv : Nat
  stopAt : Nat
  grant : Nat
  poll : Nat
  src : Fin 2
  pair : Nat
  deriving Inhabited

structure WireTime where
  pack : Nat
  credit : Nat
  place : Nat
  deriving Inhabited

structure Visit where
  offer : Nat
  observe : Nat
  work : Nat
  doneAt : Nat
  report : Nat
  scan : Nat
  sampled : Nat
  last : Nat
  deriving Inhabited

structure Plan where
  batches : List BatchTime
  sources : List (List WireTime)
  peers : List (List (List Visit))

namespace Plan
def batch (t : Plan) (k : Nat) := (t.batches[k]?).getD default
def wire (t : Plan) (s : Fin 2) (k : Nat) :=
  (((t.sources[s.val]?).getD [])[k]?).getD default
def visit (t : Plan) (s : Fin 2) (r : Peer) (k : Nat) :=
  (((((t.peers[s.val]?).getD [])[r.val]?).getD [])[k]?).getD default

variable (t : Plan)
def f (j : Nat) := (t.batch (j/2)).send + 100*(j%2)
def owner (j : Nat) := (t.batch (j/2)).src
def q (j : Nat) := 2*(t.batch (j/2)).pair + j%2
def pos (s : Fin 2) (q : Nat) := 2*(t.wire s (q/2)).place + q%2
def host (s : Fin 2) (q : Nat) := (t.wire s (q/2)).pack + 2*(q%2)
def ack (b : Nat) := (t.batch b).recv + 500
def signal (b : Nat) := (t.batch b).send + 300
def ends (b : Nat) := (t.batch b).stopAt
def paid (b : Nat) := t.ends b = b
def r (j : Nat) := (t.batch (j/2)).recv + 100*(j+2-2*t.ends (j/2))
def seen (j : Nat) := (t.batch (j/2)).recv
def permit (j : Nat) := (t.batch (j/2)).poll
def grant (j : Nat) := (t.batch (j/2)).grant
def tail (s : Fin 2) (b : Nat) := (t.wire s b).pack + 70
def head (s : Fin 2) (b : Nat) := (t.wire s b).credit

def point (d : LedgerData) (rs : List Row) (j : Nat) :=
  let b := j/2
  let s := t.owner j
  let i := t.q j
  let z := t.batch b
  let v := t.visit s 7 (i/2)
  let p := t.ends b
  let a := t.grant j
  let l := (rs[j]?).getD ⟨0,0,0,0,0,0,0,[]⟩
  l.domain = s.val ∧ l.q = i ∧ i < 64 ∧ t.pos s i = j ∧
  l.target = 128*s.val+i ∧ l.tag = 0x3f001080 + 1024*s.val+i ∧
  l.tailValue = 2*p+2 ∧ l.grant = a ∧
  l.refunds = (if j+1 = 2*p+2 then [⟨if j=127 then 9 else 10,480,101660,4⟩] else []) ∧
  (d.periods[b]?).map (fun w => (w.source,w.lo,w.upto)) = some (s,2*(i/2),2*v.offer+2) ∧
  b ≤ p ∧ p ≤ b+1 ∧ p < 64 ∧ t.ends p = p ∧ z.recv = (t.batch p).recv ∧
  t.signal p < t.seen j ∧ (p+1 < 64 → t.seen j < t.signal (p+1)) ∧
  z.reserve + 100 < z.send ∧ z.send = v.work ∧ t.r j + 90 < t.ack p ∧
  t.ack p < 2000000 ∧
  (j+1 < 128 → t.f j + 90 < t.f (j+1) ∧ t.r j + 90 < t.r (j+1)) ∧
  (b+1 < 64 → t.signal b < (t.batch (b+1)).reserve) ∧
  (j < 4 → a = 0) ∧
  (4 ≤ j → a = 2*t.ends (b-2)+2 ∧
    (let k := a/2-1
     k < b ∧ t.ends k = k ∧ t.ack k < t.permit j ∧ t.permit j ≤ z.reserve ∧
     (k+1 < 64 → t.permit j < t.ack (k+1)) ∧
     (if 2*b - t.grant (j-2) < 3 then
        t.permit j = t.permit (j-2) ∧ a = t.grant (j-2)
      else t.permit j = z.reserve)))

instance (d : LedgerData) (rs : List Row) (j : Nat) : Decidable (t.point d rs j) := by
  unfold point;dsimp only;infer_instance

end Plan
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
