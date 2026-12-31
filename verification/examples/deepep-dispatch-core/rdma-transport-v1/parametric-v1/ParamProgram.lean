import ParamQueue
import PackWord
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Pack

abbrev XWord := Fin 384
abbrev K := Fin 4
inductive F
  | x (w : XWord) | domain | mask | idx (k : K) | weight (k : K)
  deriving DecidableEq
inductive Use
  | x (w : XWord) | domain (l : Lane) | mask (l : Lane) | idx (k : K) | weight (k : K)
def Use.field : Use → F
  | .x w => .x w | .domain _ => .domain | .mask _ => .mask
  | .idx k => .idx k | .weight k => .weight k

structure Input where
  data : D → Nat → F → Nat
  lo : Nat
  experts : Nat

namespace Q
variable {q : Q} (d : Input)
def raw (q : Q) (j : q.I) := d.data (q.src j) (q.toRoute.token j)
def wire (q : Q) (j : q.I) : F → Nat
  | .domain => q.toRoute.domain j
  | .idx k => raw d q j (.idx k) % 4294967296
  | f => raw d q j f

def answer (q : Q) (j : q.I) : F → Nat
  | .idx k => localize d.lo d.experts (raw d q j (.idx k))
  | .weight k => filterWeight (localize d.lo d.experts (raw d q j (.idx k))) (raw d q j (.weight k))
  | f => wire d q j f

def compute (u : Use → Nat) (tile : XWord → Nat) : F → Nat
  | .x w => tile w
  | .domain => u (.domain 0)
  | .mask => u (.mask 0)
  | .idx k => localize d.lo d.experts (widen (u (.idx k)))
  | .weight k => filterWeight (localize d.lo d.experts (widen (u (.idx k)))) (u (.weight k))

def legal (q : Q) := ∀ (j : q.I) k, admissible (raw d q j (.idx k))

theorem compute_ok (hd : legal d q) (j : q.I) :
    compute d (fun u => wire d q j u.field) (fun w => wire d q j (.x w)) = answer d q j := by
  funext f
  cases f <;> first | rfl | simp [compute,answer,Use.field,wire,N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Pack.cast _ (hd j _)]

inductive Cell
  | tail | head | slot (s : Nat) (f : F) | tile (w : XWord) | output (row : Nat) (f : F)

-- pay n is the relaxed terminal marker. A poll is the acquisition used
-- by a reservation, possibly projected more than once from a cached head.
inductive Ev (q : Q)
  | prior (a : Cell)
  | post (k : q.Scan) | see (a : q.End) | pay (a : q.End) | poll (k : q.Wrap)
  | put (j : q.I) (f : F) | load (j : q.I) (u : Use)
  | fill (j : q.I) (w : XWord) | pull (j : q.I) (w : XWord)
  | emit (j : q.I) (f : F) | fetch (j : q.I) (f : F)

def access : Ev q → Access
  | .see _ | .poll _ | .load .. | .pull .. | .fetch .. => .read
  | _ => .write

def addr : Ev q → Cell
  | .prior a => a
  | .post _ | .see _ => .tail
  | .pay _ | .poll _ => .head
  | .put j f => .slot (j.val%q.capacity) f
  | .load j u => .slot (j.val%q.capacity) u.field
  | .fill _ w | .pull _ w => .tile w
  | .emit j f | .fetch j f => .output (q.toRoute.row j) f

structure Values (q : Q) where
  initial : Cell → Nat
  staged : q.I → XWord → Nat
  result : q.I → F → Nat

def write (v : Values q) : Ev q → Nat
  | .prior .head | .prior .tail => 0
  | .prior a => v.initial a
  | .post k => q.top k
  | .pay a => a.val
  | .put j f => wire d q j f
  | .fill j w => v.staged j w
  | .emit j f => v.result j f
  | _ => 0

def po : Ev q → Ev q → Prop
  | .post i, .post j => i.val < j.val
  | .pay a, .pay b => a.val < b.val
  | _, _ => False

def program (v : Values q) : Program (Ev q) Cell Nat where
  access := access
  address := addr
  writeValue := write d v
  programOrder := po
  release
    | .post _ => True
    | .pay a => a.val < q.n
    | _ => False
  acquire
    | .see _ | .poll _ => True
    | _ => False
  scopeCompatible := fun _ _ => True
  initializes
    | .prior _ => True
    | _ => False

abbrev Ex (q : Q) := Execution (Ev q) Nat

structure Run (h : q.Valid) (v : Values q) (e : q.Ex) : Prop where
  ok : Consistent (program d v) e
  seen : ∀ a, e.readValue (.see a) = a.val
  room : ∀ k : q.Wrap, e.readValue (.poll k) ≤ k.val.val ∧ k.val.val < e.readValue (.poll k)+q.capacity
  publish : ∀ j : q.I, ∀ k f, j.val < q.top k → e.cause (.put j f) (.post k)
  inbound : ∀ j u, e.cause (.see (h.endpoint j)) (.load j u)
  step : ∀ i j : q.I, ∀ u, i.val+1 = j.val → e.cause (.load i u) (.load j u)
  last : ∀ j : q.I, ∀ u, j.val+1 = q.batch j → e.cause (.load j u) (.pay (h.endpoint j))
  reserve : ∀ k : q.Wrap, ∀ f, e.cause (.poll k) (.put k.val f)
  land : ∀ j w, e.cause (.load j (.x w)) (.fill j w)
  ready : ∀ j w, e.cause (.fill j w) (.pull j w)
  copy : ∀ j w, e.cause (.pull j w) (.emit j (.x w))
  retireNext : ∀ i j : q.I, ∀ w, i.val+1 = j.val → e.cause (.pull i w) (.fill j w)
  deliver : ∀ j f, e.cause (.emit j f) (.fetch j f)
  staged : ∀ j w, v.staged j w = e.readValue (.load j (.x w))
  result : ∀ j, v.result j = compute d (fun u => e.readValue (.load j u)) (fun w => e.readValue (.pull j w))

end Q
end CommVerify.DeepEP.Normal
