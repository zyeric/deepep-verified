import ECStage
import ECFieldsCodec
import O1EndToEnd

/-! Same execution throughout. A full wait needs an effect-to-event
interpretation. A read-only wait needs independent destination evidence.
The input never includes the equation that collapses forwarding into
one copy, nor any payload RF or output readback. -/
namespace EveningC
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal (F Q)
open CommVerify.EventGraph CommVerify.Completion

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {a : Bytes B d} {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Direct.Map v d n E A} {w : Gear v d n E A}

def peer (m : Direct.Map v d n E A) (x : Row v d n) (f : F) :=
  m.write (.nvl x.item.point.channel x.r (x.item.point.index%4) f) x.item.point.index

/-- A read-only implementation may supply an independent visibility route
by the time of actual use. This does not prove completion at the wait. -/
inductive Visibility (P : Program E A Nat) (X : Execution E Nat)
    (m : Direct.Map v d n E A) (w : Gear v d n E A) (x : Row v d n) : Prop where
  | full (covered : (w.job x).covers 0 .full = true)
      (complete : ∀ f, Link P X (peer m x f) (w.drain x))
      (announce : Link P X (w.drain x) (w.publish x))
      (observe : Link P X (w.publish x) (w.consume x))
  | independent (written : ∀ f, Link P X (peer m x f) (w.consume x))

theorem Visibility.before {x : Row v d n} (h : Visibility P X m w x) (f) :
    Link P X (peer m x f) (w.consume x) := by
  cases h with
  | full _ complete announce observe => exact .trans (complete f) (.trans announce observe)
  | independent written => exact written f

/-- Input and output instructions use their actual operands. In particular
there is no clause stating the value of the peer store in terms of an
original source token or a landing read. -/
structure Effects (P : Program E A Nat) (X : Execution E Nat)
    (m : Direct.Map v d n E A) (w : Gear v d n E A) (a : Bytes B d) : Prop where
  pack : ∀ x f, P.writeValue (m.writer x (.rdma f)) = a.wire x f
  transmit : ∀ x f, P.writeValue (peer m x f) = X.readValue (w.pull x f)
  stage : ∀ x b, P.writeValue (m.writer x (.tile b)) = X.readValue (m.read x (.slot (.x b)))
  emit : ∀ x f, P.writeValue (m.writer x (.output f)) = Q.compute (a.input x.r)
    (fun u => X.readValue (m.read x (.slot u))) (fun b => X.readValue (m.read x (.tile b))) f

/-- Same control cut as O1. A timed premise selects which concrete handoff
must be supplied, without asserting that a tick comparison creates an edge. -/
structure Paths (P : Program E A Nat) (X : Execution E Nat)
    (m : Direct.Map v d n E A) (w : Gear v d n E A) (visible : Row v d n → Prop) : Prop where
  input : ∀ x i, At x i → ∀ f, Link P X (m.writer x (.rdma f)) (m.read x (.rdma f))
  reuseInput : ∀ x y i j, At x i → At y j →
    x.item.point.channel = y.item.point.channel → x.item.source = y.item.source →
    x.item.ticket%4 = y.item.ticket%4 → i.wait < j.pack →
    ∀ f, Link P X (w.drain x) (m.writer y (.rdma f))
  deposit : ∀ x f, Link P X (w.pull x f) (peer m x f)
  ready : ∀ x i, At x i → visible x
  beginRead : ∀ x u, Link P X (w.consume x) (m.read x (.slot u))
  endRead : ∀ x u, Link P X (m.read x (.slot u)) (w.finish x)
  reusePeer : ∀ x y i j, At x i → At y j → Owner x y →
    x.item.point.index%4 = y.item.point.index%4 → i.finish < j.copy →
    ∀ f, Link P X (w.finish x) (peer m y f)
  receiverFill : ∀ x b, Link P X (m.read x (.slot (.x b))) (m.writer x (.tile b))
  receiverRead : ∀ x b, Link P X (m.writer x (.tile b)) (m.read x (.tile b))
  reuseTile : ∀ x y, Owner x y → x.item.point.index < y.item.point.index →
    ∀ b, Link P X (m.read x (.tile b)) (m.writer y (.tile b))
  result : ∀ x f, Link P X (m.writer x (.output f)) (m.read x (.output f))
  hidden : ∀ x b, Link P X (m.read x (.tile b)) (m.writer x (.output (.x b)))
  scalar : ∀ x f u, Fields.slotInput f u → Link P X (m.read x (.slot u)) (m.writer x (.output f))

abbrev Handoffs (P : Program E A Nat) (X : Execution E Nat)
    (m : Direct.Map v d n E A) (w : Gear v d n E A) :=
  Paths P X m w (Visibility P X m w)

structure Provider (v : Pair.Trace B) (n : Nat) (a : Bytes B d) (P : Program E A Nat)
    (X : Execution E Nat) (m : Direct.Map v d n E A) (w : Gear v d n E A) : Prop where
  flight : Capture P X m w
  memory : Memory flight.cold P X m
  links : Handoffs P X m w
  effects : Effects P X m w a

theorem Capture.edges (flight : Capture P X m w) (links : Handoffs P X m w) : Edges P X m := by
  constructor
  · intro x i l t
    cases t with
    | rdma f => exact links.input x i l f
    | slot u => exact .trans ((links.ready x i l).before u.field) (links.beginRead x u)
    | tile b => exact links.receiverRead x b
    | output f => exact links.result x f
  · intro x y i j l r c s same lt f
    exact .trans (flight.released x f) (links.reuseInput x y i j l r c s same lt f)
  · intro x y i j l r c eq same lt u
    exact .trans (links.endRead x u) (links.reusePeer x y i j l r ⟨c,eq⟩ same lt u.field)
  · intro x y _ _ _ _ c eq lt b
    exact links.reuseTile x y ⟨c,eq⟩ lt b

namespace Provider
variable (h : Provider v n a P X m w)
include h

theorem operations : Operations P X m a :=
  ⟨h.effects.pack,fun x u => (h.effects.transmit x u.field).trans (h.flight.copied x u.field),
    h.effects.stage,h.effects.emit⟩

theorem edges : Edges P X m := h.flight.edges h.links

theorem binding : Binding v n a P X m :=
  ⟨h.flight.cold,h.flight.ok,h.memory,h.edges,h.operations⟩

theorem capture (x : Row v d n) (f : F) :
    X.readsFrom (w.pull x f) = w.fill x f ∧ X.readValue (w.pull x f) = a.wire x f :=
  ⟨h.flight.source x f,(h.flight.copied x f).trans ((h.binding.prefix x).values.rdma f)⟩

theorem fetch (x : Row v d n) (f : F) :
    X.readsFrom (m.read x (.output f)) = m.writer x (.output f) ∧
    X.readValue (m.read x (.output f)) = a.value x f :=
  ⟨(h.binding.prefix x).values.source _,(h.binding.prefix x).values.output f⟩

end Provider

#assert_proof_axioms Visibility.before
#assert_proof_axioms Provider.operations
#assert_proof_axioms Capture.edges
#assert_proof_axioms Provider.edges
#assert_proof_axioms Provider.binding
#assert_proof_axioms Provider.capture
#assert_proof_axioms Provider.fetch
#print axioms Provider.binding
#print axioms Provider.fetch
end EveningC
