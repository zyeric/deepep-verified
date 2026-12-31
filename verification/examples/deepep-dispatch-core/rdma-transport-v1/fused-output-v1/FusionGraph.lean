import FusionClock
import FusionWire
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

-- The index on an event is a logical generation. It is *not* part
-- of the physical location. Shared storage has one address per word.
inductive Bank where
  | input (s : Fin 2) (c : Col)
  | stage (c : Col)
  | wire (s : Fin 2) (c : Col)
  | fwd (c : Col)
  | slot (c : Col)
  | sink (w : Fin 384)
  | result (k : Sink.Key)
  | pub (s : Fin 2)
  | back (s : Fin 2)
  | report (s : Fin 2) (r : Peer)
  | retired (r : Peer)
  | tail
  | head

inductive Ev where
  | prior (slot : Nat) (c : Col)
  | write (b : Bank) (i : Nat)
  -- Actor is bank-specific. In particular wire inspectors and fetches
  -- identify reader warps, slot reads identify consumer lanes, and a
  -- successful poll may project just the representative result.
  | read (b : Bank) (i atTick actor : Nat)
  | cut (atTick role : Nat)

def cell : Bank → Nat → Nat
  | .stage _, i | .wire .., i | .slot _, i => i % 4
  | .input .., i | .result _, i => i
  | _,_ => 0

def loc : Ev → Bank × Nat
  | .prior s c => (.slot c,s)
  | .write b i | .read b i .. => (b,cell b i)
  | .cut .. => (.tail,1)

namespace Plan
variable (t : Plan)
def enabled : Bank → Nat → Prop
  | .input .., i | .stage _, i | .wire .., i => i < 64
  | .fwd _, i | .slot _, i | .sink _, i => i < 128
  | .result _, i => i < 128
  | .pub _, i | .back _, i => i < 32
  | .report s a, i => i < 32 ∧ (t.visit s a i).doneAt = i
  | .retired _, i => i = 0
  | .head, i => i < 64 ∧ t.paid i
  | .tail, i => i < 64

def tick : Bank → Nat → Nat
  | .input ..,_ => 1
  | .stage _,i => t.host 0 i + 3
  | .wire s _,i => t.host s i + 13
  | .fwd _,j => t.f j + 20
  | .slot _,j => t.f j + 70
  | .sink _,j => t.r j + 20
  | .result k,j => t.r j + Sink.writeAt k
  | .pub s,k => t.tail s k
  | .back s,k => t.head s k
  | .report s a,k => (t.visit s a k).report
  | .retired a,_ => (t.visit 0 a 0).last
  | .tail,k => t.signal k
  | .head,k => t.ack k

def stamp : Ev → Nat
  | .prior .. => 0
  | .write b i => t.tick b i
  | .read _ _ atTick _ | .cut atTick _ => atTick

def lag : Use → Nat
  | .header .. => 3
  | .x _ => 12
  | .idx _ => 55
  | .wt _ => 60

def interest : Sink.Key → Col
  | .x w => (Use.x w).col
  | .id k => (Use.idx k).col
  | .wt k => (Use.wt k).col

def inspectTime (s : Fin 2) (a : Peer) (q : Nat) :=
  let v := t.visit s a (q/2)
  v.work + (if a = 7 then 100*(q%2) else 50*(q%2) + (if v.doneAt = q/2 then 100 else 0)) + 3

def srcLane (s : Fin 2) (q : Nat) (c : Col) :=
  if c.val < 384 then c.val/4%32 else
    Origin.packLane s q ⟨(c.val-386)%4,by omega⟩

-- The membership rule is independent of causality and RF windows.
inductive Issued (t : Plan) : Bank → Nat → Nat → Nat → Prop where
  | input (s q) (c : Col) : q < 64 → (c.val < 384 ∨ 386 ≤ c.val ∧ c.val < 394) →
    Issued t (.input s c) q (t.host s q) (srcLane s q c)
  | peer (q c) : q < 64 → Issued t (.stage c) q (t.host 0 q+8) 0
  | inspect (s a q) (i : Fin 2) : q < 64 →
    Issued t (.wire s (Use.header 0 i).col) q (t.inspectTime s a q) a.val
  | fetch (s q c) : q < 64 →
    Issued t (.wire s c) q (t.f (t.pos s q)+12) 7
  | forward (j c) : j < 128 → Issued t (.fwd c) j (t.f j+60) 0
  | recv (j : Nat) (v : Use) : j < 128 →
    Issued t (.slot v.col) j (t.r j+lag v) v.lane.val
  | take (j w) : j < 128 → Issued t (.sink w) j (t.r j+61) 0
  | final (j k) : j < 128 → Issued t (.result k) j 2000002 0
  | tail (j : Nat) : j < 128 → Issued t .tail (t.ends (j/2)) (t.seen j) 0
  | head (j : Nat) : 4 ≤ j → j < 128 → Issued t .head (t.grant j/2-1) (t.permit j) 0
  | permit (s q) : 4 ≤ q → q < 64 → Issued t (.back s) (q/2-2) (t.host s q-5) (q%7)
  | visible (s a k) : k < 32 →
    Issued t (.pub s) (t.visit s a k).offer (t.visit s a k).observe a.val
  | readReport (s a k) : k < 32 → (t.visit s a k).sampled ≠ 0 →
    Issued t (.report s a) ((t.visit s a k).sampled-1) (t.visit s a k).scan s.val
  | readRetired (s a k) : k < 32 → (t.visit s a k).sampled = 0 →
    Issued t (.retired a) 0 (t.visit s a k).scan s.val

noncomputable def access : Ev → Access := by
  classical
  exact fun
    | .prior s _ => if s < 4 then .write else .other
    | .write b i => if t.enabled b i then .write else .other
    | .read b i atTick l => if Issued t b i atTick l then .read else .other
    | .cut .. => .other

def rf : Ev → Ev
  | .read b i .. => .write b i
  | e => e

def window (b : Bank) (i u : Nat) :=
  t.enabled b i ∧ t.tick b i < u ∧
    ∀ j, i < j → t.enabled b j → cell b i = cell b j → u < t.tick b j

end Plan
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
