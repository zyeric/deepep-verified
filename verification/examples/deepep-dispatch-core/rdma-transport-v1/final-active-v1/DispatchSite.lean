import FinalProject
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled


abbrev Lane := Fin 32

inductive Cmd
  | putMeta | header | takeX | index | weight | putX | putId | putWt | last | credit
  deriving DecidableEq

def Cmd.id : Cmd → Nat
  | .putMeta => 0 | .header => 1 | .takeX => 2 | .index => 3 | .weight => 4
  | .putX => 6 | .putId => 7 | .putWt => 8 | .last => 9 | .credit => 10

def Cmd.pc : Cmd → Nat
  | .putMeta => 0xb3c0 | .header => 0xa450 | .takeX => 0xa6e0 | .index => 0xb470
  | .weight => 0xb5c0 | .putX => 0xab20 | .putId => 0xb790 | .putWt => 0xb8d0
  | .last => 0xbe70 | .credit => 0xbd90

-- Arguments of dispatch_observed. Distinguish peer storage from local outputs.
inductive Base
  | arena | control | outX | outMeta | outIds | outWeights
  deriving DecidableEq

def Cmd.base : Cmd → Base
  | .header | .takeX | .index | .weight => .arena
  | .credit | .last => .control
  | .putX => .outX | .putMeta => .outMeta | .putId => .outIds | .putWt => .outWeights

def Cmd.width : Cmd → Nat
  | .takeX | .putX => 1536
  | .putId | .header | .putMeta => 8
  | _ => 4

def Cmd.step : Cmd → Nat
  | .putId => 8 | .index | .weight | .putWt => 4 | _ => 0

def Cmd.count : Cmd → Nat
  | .header => 32 | .index | .weight | .putId | .putWt => 4 | _ => 1

def Cmd.start (j r : Nat) : Cmd → Nat
  | .header => 52224+1584*(j%4)
  | .takeX => 50688+1584*(j%4)
  | .index => 52232+1584*(j%4)
  | .weight => 52248+1584*(j%4)
  | .putX => 1536*r | .putMeta => 8*r | .putId => 32*r | .putWt => 16*r
  | .last | .credit => 101692

-- Fused lane records of the same dynamic PC. The logger issues one
-- contiguous range of sequence numbers per group, projecting out the timestamp.
structure Burst where
  code : Nat
  ticket : Nat
  start : Nat
  width : Nat
  stride : Nat
  lanes : Nat
  deriving DecidableEq

def tag := 14*2^21 + 3*2^12 + 15*16
def burst (j r : Nat) (c : Cmd) : Burst :=
  ⟨tag+c.id,j,c.start j r,c.width,c.step,c.count⟩

structure Inst where
  pc : Nat
  lane : Nat
  ticket : Nat
  base : Base
  disp : Nat
  width : Nat
  deriving DecidableEq

def instanceAt (j r : Nat) (c : Cmd) (l : Nat) : Inst :=
  ⟨c.pc,l,j,c.base,c.start j r + c.step*l,c.width⟩

def first (j : Nat) := if j < 4 then 0 else 2*(j/2)
def limit (j : Nat) := max 4 (2*(j/2)+2)

-- R70 after increment versus R69 at batch entry (a510, a530).
def test3 (j : Nat) := j - first j + 1 ≥ limit j - first j
instance (j) : Decidable (test3 j) := by unfold test3;infer_instance

def observed (j r : Nat) := ([Cmd.header,.takeX,.putX,.index,.weight,.putId,.putWt] ++
  if test3 j then [if 128-(j+1) = 0 then Cmd.last else Cmd.credit] else []).map (burst j r)

structure Slice where
  src : Nat
  zero : Nat
  one : Nat
  row : Nat
  mask : Nat
  seen : Nat
  p3 : Nat
  p4 : Nat
  ge : Nat
  nz : Nat
  log : List Burst
  deriving DecidableEq

def full : Nat := 0xffffffff

def expectedAt (b : Frame) (j : J) : Slice :=
  let i := j.val
  let n := prefixCount (fun t => (b.src t).val) 0 i
  ⟨(b.src i).val,64+n,192+(i-n),dst b j,Map.mask (b.src i) (b.q i),limit i,
   if test3 i then full else 0,full-1,full-15,if test3 i ∧ 0 < 128-(i+1) then 1 else 0,
   observed i (dst b j)⟩

def Cert (b : Frame) (t : List Slice) :=
  t.length = 128 ∧ ∀ j : J, t[j.val]? = some (expectedAt b j)

theorem bounds (j : J) :
    first j ≤ j.val ∧ j.val < limit j ∧ limit j ≤ 128 ∧
    (test3 j ↔ j.val+1 = limit j) ∧ (128-(j.val+1)=0 ↔ j.val=127) := by
  unfold test3 first limit
  split <;> omega

theorem advance (j i : J) (h : i.val = j.val+1) :
    (if test3 j then first i = i.val ∧ i.val = limit j
     else first i = first j ∧ limit i = limit j) := by
  unfold test3 first limit
  split <;> split <;> split <;> omega

theorem batch {b} (h : Profile b) (j : J) : b.s.seen j = limit j :=
  (h.valid.fits j).2.2.2.2.2.2.2.1

theorem distinctPC (a b : Cmd) (eq : a.pc = b.pc) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

#assert_proof_axioms bounds
#assert_proof_axioms advance
#assert_proof_axioms batch
#assert_proof_axioms distinctPC
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch
