import PulseClock
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

-- One instance per (dst, channel, peer). The underlying cell does
-- not include a ticket, ordinal, or a publication's scalar value.
inductive Cell where
  | tail
  | head
  | slot (i : Nat) (c : Col)

inductive Op where
  | post (k : Nat)
  | see (a : Nat)
  | pay (a : Nat)
  | poll (k : Nat)
  | prior (i : Fin 4) (c : Col)
  | put (j : Nat) (c : Col)
  | load (j : Nat) (v : Use)

def Op.cell : Op → Cell
  | .post _ | .see _ => .tail
  | .pay _ | .poll _ => .head
  | .prior i c => .slot i.val c
  | .put j c => .slot (j%4) c
  | .load j v => .slot (j%4) v.col

namespace Shape
variable (s : Shape)

def access : Op → Access
  | .prior .. => .write
  | .post k => if k < s.m then .write else .other
  | .see a => if s.paid a then .read else .other
  | .pay a => if s.paid a then .write else .other
  | .poll k => if k < s.m ∧ s.needHead k then .read else .other
  | .put j _ => if j < s.n then .write else .other
  | .load j _ => if j < s.n then .read else .other

-- Successful polls only. The head and tail each have one issuing
-- lane. Transfer and cross-lane edges are kept outside local PO.
inductive PO (s : Shape) : Op → Op → Prop where
  | send (i k) : i < k → k < s.m → PO s (.post i) (.post k)
  | fund (p k) : p ≤ k → k < s.m → s.needHead p → PO s (.poll p) (.post k)
  | gate (i k) : i < k → k < s.m → s.needHead k → PO s (.post i) (.poll k)
  | submit (a b) : s.paid a → s.paid b → a ≤ b → PO s (.see a) (.pay b)
  | next (a b) : s.paid a → s.paid b → a < b → PO s (.pay a) (.see b)
  | ordered (a b) : s.paid a → s.paid b → a < b → PO s (.pay a) (.pay b)

def value (x old : Body) : Op → Nat
  | .post k => s.upper k
  | .pay a => a
  | .prior i c => old i c
  | .put j c => x j c
  | _ => 0

def program (x old : Body) : Program Op Cell Nat where
  access := s.access
  address := Op.cell
  writeValue := s.value x old
  programOrder := PO s
  release
    | .post _ => True
    | .pay a => a < s.n
    | _ => False
  acquire
    | .see _ | .poll _ => True
    | _ => False
  initializes
    | .prior .. => True
    | _ => False
  scopeCompatible _ _ := True

def stamp (f : Nat → Nat) : Op → Nat
  | .prior .. => 0
  | .post k => 100*s.post k
  | .see a => 100*s.watch f a
  | .pay a => 100*s.ack a + 90
  | .poll k => 100*s.reserve k
  | .put j _ => s.tx j
  | .load j v => s.rx j v

def source (f : Nat → Nat) : Op → Op
  | .see a => .post (f a)
  | .poll k => .pay (s.grant k)
  | .load j v => .put j v.col
  | op => op

def run (x old : Body) (f : Nat → Nat) : Execution Op Nat where
  readsFrom := s.source f
  readValue u := s.value x old (s.source f u)
  cause a b := s.stamp f a < s.stamp f b
  coherence a b := s.access a = .write ∧ s.access b = .write ∧
    a.cell = b.cell ∧ s.stamp f a < s.stamp f b

theorem reads {u} (rd : s.access u = .read) :
    (∃ a, u = .see a ∧ s.paid a) ∨
    (∃ k, u = .poll k ∧ k < s.m ∧ s.needHead k) ∨
    ∃ j v, u = .load j v ∧ j < s.n := by
  cases u <;> simp [access] at * <;> (try split at rd) <;> simp_all

theorem writes {w} (wr : s.access w = .write) :
    (∃ k, w = .post k ∧ k < s.m) ∨ (∃ a, w = .pay a ∧ s.paid a) ∨
    (∃ i c, w = .prior i c) ∨ ∃ j c, w = .put j c ∧ j < s.n := by
  cases w <;> simp [access] at * <;> (try split at wr) <;> simp_all

-- The only lane-to-lane or proxy assumptions in the universal result.
-- For X "load" denotes service, not merely issue.
structure Delivery (s : Shape) (X : Execution Op Nat) : Prop where
  publish : ∀ j, j < s.n → ∀ c, X.cause (.put j c) (.post (s.own j))
  ready : ∀ j, j < s.n → ∀ v, X.cause (.see (s.seen j)) (.load j v)
  depart : ∀ j, j < s.n → ∀ v, X.cause (.load j v) (.pay (s.seen j))
  reserve : ∀ j, 4 ≤ j → j < s.n → ∀ c, X.cause (.poll (s.origin (s.own j))) (.put j c)

structure Records (s : Shape) (X : Execution Op Nat) : Prop where
  observed : ∀ a, s.paid a → X.readValue (.see a) = a
  retained : ∀ k, k < s.m → s.needHead k → X.readValue (.poll k) = s.grant k

end Shape
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
