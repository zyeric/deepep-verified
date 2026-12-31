import ECProvider
import O1ReadFrom

/-! The optional comparison with a fixed Safe.Execution. Its endpoints
are matched by their queue position and original key. The comparison does
not construct a Joint, change the history, or assume a commuting RF square. -/
namespace EveningC.Compare
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open Q1.Progress.Output.Bridge Q1.Progress.Output.Bridge.Readback
open CommVerify.DeepEP.Normal hiding D Input Lane
open CommVerify.EventGraph

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat} {r : R}
  {a : Bytes B d} {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Direct.Map v d n E A} {w : Gear v d n E A}
  {plan : Safe.Plan} {q : Q} {e : Item}

def stage : Tap → Stage
  | .slot u => .slot u
  | .tile b => .tile b
  | .output f => .output f

structure Image (m : Direct.Map v d n E A) (x : Row v d n) (i : q.I)
    (embed : Q.Ev q → E) : Prop where
  reader : ∀ t : Tap, embed (t.reader i) = m.read x (stage t)
  writer : ∀ t : Tap, embed (t.writer i) = m.writer x (stage t)

theorem wire (x : Row v d n) (i : q.I)
    (key : x.item.key B = (q.src i,q.token i)) (f : F) :
    a.wire x f = Q.wire (a.input x.r) q i f := by
  have legal := a.legal _ _ x.actual.eligible.1
  rw [Bytes.wire,key]
  rw [key] at legal
  cases f with
  | x b => exact Chain.Packed.hidden _ _ _ b
  | domain => exact Chain.Packed.domain _ _ _
  | mask => exact Chain.Packed.masked _ _ _ legal
  | idx k => exact Chain.Packed.idx _ _ _ k
  | weight k => exact Chain.Packed.weight _ _ _ legal k

variable (h : Provider v n a P X m w)
include h

theorem stores {x : Row v d n} {i : q.I} {embed : Q.Ev q → E}
    (key : x.item.key B = (q.src i,q.token i)) (im : Image m x i embed) :
    Stores P X embed (a.input x.r) i := by
  have rd (u) : embed (.load i u) = m.read x (.slot u) := im.reader (.slot u)
  have pull (b) : embed (.pull i b) = m.read x (.tile b) := im.reader (.tile b)
  have put (u : Use) : P.writeValue (embed (.put i u.field)) = a.wire x u.field := by
    change P.writeValue (embed ((Tap.slot u).writer i)) = _
    rw [im.writer]
    exact (h.operations.copy x u).trans ((h.binding.prefix x).values.rdma u.field)
  constructor
  · intro f
    rw [← wire (a := a) x i key f]
    cases f with
    | x b => exact put (.x b)
    | domain => exact put (.domain 0)
    | mask => exact put (.mask 0)
    | idx k => exact put (.idx k)
    | weight k => exact put (.weight k)
  · intro b
    rw [rd,show embed (.fill i b) = _ from im.writer (.tile b)]
    exact h.effects.stage x b
  · intro f
    simp only [rd,pull,show embed (.emit i f) = _ from im.writer (.output f)]
    exact h.effects.emit x f

theorem compare (align : Aligned v n d plan r) (z : Safe.Execution plan)
    (input : a.input r = plan.input r)
    (actual : Actual v d r n e) (embed : Q.Ev (plan.q e.point.channel r) → E)
    (im : Image m ⟨r,e,actual⟩ (index align actual) embed) :
    let i := index align actual
    let g := (z.run e.point.channel).e r
    ∀ t : Tap, Lift X embed g i t ∧
      X.readValue (embed (t.reader i)) = g.readValue (t.reader i) := by
  let x : Row v d n := ⟨r,e,actual⟩
  let i := index align actual
  let c := e.point.channel
  have matched := align.matchAt actual i rfl
  have field := fieldsOf z matched
  have lift (t : Tap) : Lift X embed ((z.run c).e r) i t := by
    unfold Lift
    rw [show ((z.run c).e r).readsFrom (t.reader i) = t.writer i from sameWriter field t,
      im.reader,im.writer]
    exact (h.binding.prefix x).values.source _
  have run := (Q.Tma.Edges.localRun
    (((z.run c).flow.reduce (plan.valid c) r _ _).mp ((z.run c).ready r))).run
      ((plan.valid c).route r).sample.2.2
  have store := stores h matched.2.2.2.1 im
  change Stores P X embed (a.input r) i at store
  rw [input] at store
  have typed (t : Tap) : P.access (embed (t.reader i)) = .read := by
    rw [im.reader]
    exact (h.memory.layout h.flight.ok (h.edges.ordered h.flight.cold h.flight.ok)
      h.operations _).reader x
  exact fun t => ⟨lift t,values run h.flight.ok store typed (sameWriter field) lift t⟩

#assert_proof_axioms wire
#assert_proof_axioms stores
#assert_proof_axioms compare
#print axioms compare
end EveningC.Compare
