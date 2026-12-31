import SparseWindow
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

open Fused (Ev Bank)
open Fused.Plan (Part)
inductive Event where
  | nvl (op : Op)
  | aux (e : Ev)

abbrev Addr := Sum Cell (Bank × Nat)
namespace Map
variable (p : Map)

def valueAt (s : Fin 2) (i : Nat) (c : Col) :=
  let x := p.inputs s i ⟨(c.val-386)%4,by omega⟩
  if c.val = 0 then 0x3f001080+1024*s.val+(64+i)
  else if c.val < 384 then 0x40000000+1048576*s.val+512*(64+i)+c.val
  else if c.val = 384 then s.val else if c.val = 385 then mask s i
  else if c.val < 390 then x.1%4294967296
  else if c.val < 394 then x.2 else 0

def raw (s : Fin 2) (i : Nat) (c : Col) :=
  if h : 386 ≤ c.val ∧ c.val < 390 then (p.inputs s i ⟨c.val-386,by omega⟩).1
  else p.valueAt s i c

def emitted (j : Nat) : Sink.Key → Nat
  | .x w => p.s.payload j (Use.x w).col
  | .id l => (expected (p.arg j l)).1
  | .wt l => (expected (p.arg j l)).2

def bits : Bank → Nat → Nat
  | .input a c,i => p.raw a i c
  | .stage c,i => p.valueAt 0 i c
  | .wire a c,i => p.valueAt a i c
  | .fwd c,j | .slot c,j => p.s.payload j c
  | .sink w,j => p.s.payload j (Use.x w).col
  | .result k,j => p.emitted j k
  | .retired _,_ => 1
  | _,i => 2*i+2

noncomputable def kind : Event → Access
  | .nvl u => p.s.access u
  | .aux u => p.access u

def addr : Event → Addr
  | .nvl u => .inl u.cell
  | .aux u => .inr (p.loc u)

def writtenAt (old : Body) : Event → Nat
  | .nvl u => p.s.value p.s.payload old u
  | .aux (.write b i) => p.bits b i
  | _ => 0

-- The header precedes the receiver's lane-zero TMA issue marker.
-- Leave room after the chosen acquire, even if that read is early.
def ringTime (f : Nat → Nat) (u : Op) :=
  match u with
  | .load j (.header ..) => 10000*p.s.watch f (p.s.seen j)+50
  | _ => 100*p.s.stamp f u

def time (f : Nat → Nat) : Event → Nat
  | .nvl u => p.ringTime f u
  | .aux u => p.stamp u

def rf (f : Nat → Nat) : Event → Event
  | .nvl u => .nvl (p.s.source f u)
  | .aux u => .aux (Fused.Plan.rf u)

def fetch (j : Nat) (c : Col) : Event :=
  .aux (.read (.wire (p.src j) c) (p.q j) (p.beginAt false j+100) 0)

def service : Part → Nat → Event
  | .forward c,j => p.fetch j c
  | .recv w,j => .nvl (.load j (.x w))

def take (a : Part) (j : Nat) : Event :=
  .aux (.read a.shared j (p.beginAt a.rx j+410) 0)

def target : Part → Nat → Event
  | .forward c,j => .nvl (.put j c)
  | .recv w,j => .aux (.write (.result (.x w)) j)

def step (side : Bool) (j offset : Nat) : Event :=
  .aux (.cut (p.beginAt side j + offset) (if side then 448 else 224))

def consume (j : Nat) (k : Sink.Key) : Event := .aux (.read (.result k) j 100000002 0)

def reissue (g : Nat → Nat) (side : Bool) (j : Nat) : Event :=
  if side then .aux (.cut (10000*p.s.watch g (p.s.seen j)+51) 448)
  else p.step false j 20

inductive PO (p : Map) : Event → Event → Prop where
  | control {u v} : Shape.PO p.s u v → PO p (.nvl u) (.nvl v)
  | resume (side j) : PO p (p.step side j 240) (p.step side j 280)
  | commit (side j) : PO p (p.step side j 280) (p.step side j 300)
  | drain (side j) : PO p (p.step side j 300) (p.step side j 650)
  | reuse (side i j g) : p.s.Picks g → i < j → j < 26 → PO p (p.step side i 650) (p.reissue g side j)
  | submit (j) : j < 26 → PO p (p.step false j 650) (.nvl (.post (p.s.own j)))
  | refund (j) : j < 26 → PO p (p.step true j 700) (.nvl (.pay (p.s.seen j)))
  | publish (a i j) : i < j → j < 32 →
      PO p (.aux (.write (.pub a) i)) (.aux (.write (.pub a) j))
  | user (j k) : PO p (.aux (.cut 100000001 1024)) (consume j k)

noncomputable def program (old : Body) : Program Event Addr Nat where
  access := p.kind
  address := p.addr
  programOrder := p.PO
  writeValue := p.writtenAt old
  release
    | .nvl e => (p.s.program p.s.payload old).release e
    | .aux (.write b _) => Fused.Plan.sync b
    | _ => False
  acquire
    | .nvl e => (p.s.program p.s.payload old).acquire e
    | .aux (.read b ..) => Fused.Plan.sync b
    | _ => False
  scopeCompatible _ _ := True
  initializes
    | .nvl (.prior ..) => True
    | _ => False

noncomputable def run (old : Body) (f : Nat → Nat) : Execution Event Nat where
  readsFrom := p.rf f
  readValue u := p.writtenAt old (p.rf f u)
  cause a b := p.time f a < p.time f b
  coherence a b := p.kind a = .write ∧ p.kind b = .write ∧
    p.addr a = p.addr b ∧ p.time f a < p.time f b

end Map
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
