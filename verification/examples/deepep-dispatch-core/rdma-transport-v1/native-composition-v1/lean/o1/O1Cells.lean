import O1Fields

/-! Direct receiver client. The input is any one fixed external event
graph, with its own addresses, values, sources and orders. We do not
require an archived Safe.Plan or assume a payload readsFrom result. -/
namespace Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal
open CommVerify.EventGraph

structure Row {B : Launch} (v : Pair.Trace B) (d : D) (n : Nat) where
  r : R
  item : Item
  actual : Actual v d r n item

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}

inductive Stage where
  | rdma (f : F)
  | slot (u : Use)
  | tile (w : XWord)
  | output (f : F)

inductive Cell where
  | rdma (c : D) (s : S) (slot : Nat) (f : F)
  | nvl (c : D) (r : R) (slot : Nat) (f : F)
  | tile (c : D) (r : R) (w : XWord)
  | output (r : R) (row : Nat) (f : F)

def cell (x : Row v d n) : Stage → Cell
  | .rdma f => .rdma x.item.point.channel x.item.source (x.item.ticket%4) f
  | .slot u => .nvl x.item.point.channel x.r (x.item.point.index%4) u.field
  | .tile w => .tile x.item.point.channel x.r w
  | .output f => .output x.r (x.item.row B d x.r) f

def ticket (x : Row v d n) : Stage → Nat
  | .rdma _ => x.item.ticket
  | .slot _ | .tile _ => x.item.point.index
  | .output _ => 0

/-- A store can be shared by many observers. Its identity names one
physical unit of the projection, and an unbounded generation ticket. -/
structure Map (v : Pair.Trace B) (d : D) (n : Nat) (E A : Type) where
  addr : Cell → A
  write : Cell → Nat → E
  read : Row v d n → Stage → E

variable {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Map v d n E A}

def Map.writer (m : Map v d n E A) (x : Row v d n) (t : Stage) :=
  m.write (cell x t) (ticket x t)

/-- Whole-cell coverage is an obligation on the supplied program.
Include every possible write to an accessed cell, even if never read.
For a prefix, later or unconsumed writers cannot silently be omitted. -/
structure Plane (P : Program E A Nat) (m : Map v d n E A) (t : Stage) : Prop where
  reader : ∀ x, P.access (m.read x t) = .read
  writer : ∀ x, P.access (m.writer x t) = .write
  regular : ∀ x, ¬ P.initializes (m.writer x t)
  load : ∀ x, P.address (m.read x t) = m.addr (cell x t)
  store : ∀ x, P.address (m.writer x t) = m.addr (cell x t)
  cover : ∀ (x : Row v d n) w, P.access w = .write → P.address w = m.addr (cell x t) →
    P.initializes w ∨ ∃ y, cell y t = cell x t ∧ w = m.writer y t

abbrev Layout (P : Program E A Nat) (m : Map v d n E A) := ∀ t, Plane P m t

structure Ordered (X : Execution E Nat) (m : Map v d n E A) : Prop where
  supply : ∀ x t, X.cause (m.writer x t) (m.read x t)
  recycle : ∀ x y t, cell x t = cell y t → ticket x t < ticket y t →
    X.cause (m.read x t) (m.writer y t)

theorem Plane.current {t : Stage} (binding : Plane P m t) (ok : Consistent P X) (order : Ordered X m)
    (x : Row v d n) : X.readsFrom (m.read x t) = m.writer x t := by
  apply ok.readsFromUnique (binding.reader x) (order.supply x t)
  intro w typed addr
  have same := addr.trans (binding.load x)
  have pair := same.trans (binding.store x).symm
  rcases binding.cover x w typed same with initial | ⟨y,loc,rfl⟩
  · exact .inr (.inl (ok.initializationCoherent typed (binding.writer x) pair
      initial (binding.regular x)))
  · rcases Nat.lt_trichotomy (ticket y t) (ticket x t) with lt|eq|gt
    · exact .inr (.inl (ok.causalWritesCoherent typed (binding.writer x) pair
        (ok.causeTrans (order.supply y t) (order.recycle y x t loc lt))))
    · exact .inl (by rw [Map.writer,Map.writer,loc,eq])
    · exact .inr (.inr (order.recycle x y t loc.symm gt))

theorem current (ok : Consistent P X) (binding : Layout P m) (order : Ordered X m)
    (x : Row v d n) (t : Stage) : X.readsFrom (m.read x t) = m.writer x t :=
  (binding t).current ok order x

theorem rowUnique {x y : Row v d n} (f : F) (same : cell x (.output f) = cell y (.output f)) :
    x = y := by
  rcases x with ⟨r,e,a⟩
  rcases y with ⟨r',g,b⟩
  simp only [cell,Cell.output.injEq] at same
  obtain ⟨rfl,h,_⟩ := same
  have eq := a.byRow b h
  subst g
  rfl

#assert_proof_axioms Plane.current
#assert_proof_axioms current
#assert_proof_axioms rowUnique
end Q1.Progress.Output.Direct
