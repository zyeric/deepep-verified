import DInPlace

/-! Optional strengthened model. Only add explicitly named program-order
edges which were already causal. Do not modify any event, access,
address, operation, read, coherence, host event, or execution. This is
a modeling decision, not an inference about program order in hardware. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.EventGraph CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000

structure Schedule (g : Graph) where
  extra : g.E → g.E → Prop
  justified : ∀ {i j}, extra i j → g.x.cause i j

namespace Schedule
variable {g : Graph} (s : Schedule g)

def program : Program g.E g.A Nat :=
  { g.p with programOrder := fun i j => g.p.programOrder i j ∨ s.extra i j }

theorem consistent : Consistent s.program g.x where
  rfIsWrite := g.ok.rfIsWrite
  rfSameAddress := g.ok.rfSameAddress
  valueAgreement := g.ok.valueAgreement
  programOrderCausal po := po.elim g.ok.programOrderCausal s.justified
  directSyncCausal := g.ok.directSyncCausal
  causeTrans := g.ok.causeTrans
  causeIrrefl := g.ok.causeIrrefl
  coherenceTyped := g.ok.coherenceTyped
  coherenceTrans := g.ok.coherenceTrans
  coherenceIrrefl := g.ok.coherenceIrrefl
  coherenceTotal := g.ok.coherenceTotal
  causalWritesCoherent := g.ok.causalWritesCoherent
  initializationCoherent := g.ok.initializationCoherent
  noCommunicationCycle := by
    intro i j f b
    have prior : Communication g.p g.x j i := by
      cases b with
      | readsFrom rd => exact .readsFrom rd
      | fromRead rd co => exact .fromRead rd co
    exact g.ok.noCommunicationCycle f prior

abbrev graph : Graph := ⟨g.E,g.A,s.program,g.x,s.consistent⟩

theorem link {i j} (h : Direct.Link g.p g.x i j) :
    Direct.Link s.program g.x i j := by
  induction h with
  | localOrder l => exact .localOrder (.inl l)
  | synchronize l rd rf rel acq scope r =>
    exact .synchronize (.inl l) rd rf rel acq scope (.inl r)
  | trans _ _ a b => exact .trans a b

def inclusion : DHost.Inclusion g s.graph where
  keep e := e
  image m := {
    event := m.event
    addr := m.addr
    inj := m.inj
    separate := m.separate
    typed := m.typed
    located := m.located
    stores := m.stores
    init := m.init
    ordered := m.ordered
    release := m.release
    acquire := m.acquire
    scope := m.scope
    cover := m.cover }
  event _ _ := rfl
  source _ := rfl
  value _ := rfl
  co _ _ := Iff.rfl
  cause _ _ := Iff.rfl

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {d : D} {z : DeviceView v n u g} {b : Consumer.Both v n u}

theorem mapped (z : DeviceView v n u g) (d : D) :
    Stack.output (z.move s.inclusion) d = Stack.output z d := by
  have same := s.inclusion.remap (z.port d).capture id (fun _ _ _ => rfl) v n d
  exact same

def observers (o : Observers z) : Observers (z.move s.inclusion) where
  host := o.host
  ordered := by
    intro k
    change DHost.Reader s.program g.x (Stack.output (z.move s.inclusion) k) (o.host k)
    rw [s.mapped]
    exact ⟨fun x f => ⟨((o.ordered k).cell x f).read,((o.ordered k).cell x f).address⟩,
      fun x f => s.link ((o.ordered k).sync x f)⟩
  distinct := by
    intro k x f
    change _ ≠ (Stack.output (z.move s.inclusion) k).read x (.output f)
    rw [s.mapped]
    exact o.distinct k x f

def device (y : InPlace b g) : InPlace b s.graph where
  received d := s.inclusion.capture (y.received d)
  anchored := y.anchored
  visible k := by
    intro r j byte f
    exact y.visible k j byte f

theorem view (y : InPlace b g) (rings : Consumer.Rings b) :
    (s.device y).view rings = (y.view rings).move s.inclusion := rfl

#assert_proof_axioms consistent
#assert_proof_axioms link
#assert_proof_axioms mapped
#assert_proof_axioms observers
#assert_proof_axioms device
#assert_proof_axioms view
#print axioms view
end Schedule
end Q1.Progress.Output.Dispatch
