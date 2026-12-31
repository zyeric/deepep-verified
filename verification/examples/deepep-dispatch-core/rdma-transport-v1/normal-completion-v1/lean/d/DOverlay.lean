import DSchedule
import DFused
import DSource

/-! The extra local edges are indexed by the exact row and actual
data dependencies of Q.compute. There are no additional completion edges,
writer selections or changes to RF. Every proposed edge is checked
against a causal relation already fixed before this construction. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2900000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {d : D}

namespace Schedule
variable (s : Schedule g) {m : Direct.Map v d n g.E g.A}
    {w : EveningC.Gear v d n g.E g.A}

theorem plane {t} (h : Direct.Plane g.p m t) : Direct.Plane s.program m t :=
  ⟨h.reader,h.writer,h.regular,h.load,h.store,h.cover⟩

theorem memory {cold} (h : Direct.Memory cold g.p g.x m) :
    Direct.Memory cold s.program g.x m :=
  ⟨fun f => s.plane (h.rdma f),fun t => s.plane (h.slot t),fun b => s.plane (h.tile b),
    h.fetch,h.destination,h.emit,h.regular,h.stores,h.unique,h.writers⟩

theorem buffer (h : EveningC.Buffer g.p g.x w) :
    EveningC.Buffer s.program g.x w :=
  ⟨h.load,h.store,h.regular,h.fromTile,h.toTile,h.cover⟩

theorem flight (o : Observers z) (h : EveningC.Capture g.p g.x m w) :
    EveningC.Capture s.program g.x (Live.mapping o m) w where
  cold := h.cold
  ok := s.consistent
  buffer := s.buffer h.buffer
  visit := h.visit
  tagged := h.tagged
  waited := h.waited
  write := h.write
  inbound x f := s.link (h.inbound x f)
  arrived x f := s.link (h.arrived x f)
  issued x := s.link (h.issued x)
  reads x f := s.link (h.reads x f)
  returns x f done := s.link (h.returns x f done)
  again x y i j l r own lt f := s.link (h.again x y i j l r own lt f)

theorem visible (o : Observers z) {x : Direct.Row v d n}
    (h : EveningC.Visibility g.p g.x m w x) :
    EveningC.Visibility s.program g.x (Live.mapping o m) w x := by
  cases h with
  | full cv done send observe =>
    exact .full cv (fun f => s.link (done f)) (s.link send) (s.link observe)
  | independent done => exact .independent (fun f => s.link (done f))

#assert_proof_axioms plane
#assert_proof_axioms memory
#assert_proof_axioms buffer
#assert_proof_axioms flight
#assert_proof_axioms visible
#print axioms flight
end Schedule

namespace Overlay
def Uses : Direct.Stage → F → Prop
  | .tile b, f => f = .x b
  | .slot t, f => EveningC.Fields.slotInput f t
  | _, _ => False

def Before (z : DeviceView v n u g) (m : ∀ d, Direct.Map v d n g.E g.A) :=
  ∀ d, ∀ x : Direct.Row v d n, ∀ t f, Uses t f →
    g.x.cause ((m d).read x t) ((Stack.output z d).writer x (.output f))

variable {m : ∀ d, Direct.Map v d n g.E g.A} (pre : Before z m)

def schedule : Schedule g where
  extra i j := ∃ d, ∃ x : Direct.Row v d n, ∃ t f, Uses t f ∧
    i = (m d).read x t ∧ j = (Stack.output z d).writer x (.output f)
  justified := by
    rintro _ _ ⟨k,x,t,f,uses,rfl,rfl⟩
    exact pre k x t f uses

theorem localEdge (x : Direct.Row v d n) (t : Direct.Stage) (f : F) (uses : Uses t f) :
    Direct.Link (schedule pre).program g.x ((m d).read x t)
      ((Stack.output z d).writer x (.output f)) :=
  .localOrder (.inr ⟨d,x,t,f,uses,rfl,rfl⟩)

#assert_proof_axioms schedule
#assert_proof_axioms localEdge
#print axioms localEdge
end Overlay
end Q1.Progress.Output.Dispatch
