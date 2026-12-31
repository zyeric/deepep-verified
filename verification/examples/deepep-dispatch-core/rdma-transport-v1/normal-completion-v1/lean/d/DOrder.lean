import DRestrict

/-! Strengthen a model order without changing any same-location order,
program operation, read, source, value or coherence relation. A level
assignment is accepted only if the original causal chains are monotone
and every same-location strict comparison was already justified. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

structure Order (g : Graph) where
  level : g.E → Nat
  rises : ∀ {e f}, g.x.cause e f → level e ≤ level f
  localize : ∀ {e f}, g.p.address e = g.p.address f → level e < level f → g.x.cause e f

namespace Order
variable {g : Graph} (p : Order g)
def x : Execution g.E Nat :=
  { g.x with cause := fun i j => g.x.cause i j ∨ p.level i < p.level j }

theorem localCause {i j : g.E} (eq : g.p.address i = g.p.address j) :
    p.x.cause i j ↔ g.x.cause i j :=
  ⟨fun edge => edge.elim id (p.localize eq),Or.inl⟩

theorem communication {i j : g.E} (edge : Communication g.p p.x i j) :
    Communication g.p g.x i j ∧ g.p.address i = g.p.address j := by
  cases edge with
  | readsFrom rd => exact ⟨.readsFrom rd,g.ok.rfSameAddress rd⟩
  | fromRead rd co => exact ⟨.fromRead rd co,
      (g.ok.rfSameAddress rd).symm.trans (g.ok.coherenceTyped co).2.2⟩

theorem valid : Consistent g.p p.x where
  rfIsWrite := g.ok.rfIsWrite
  rfSameAddress := g.ok.rfSameAddress
  valueAgreement := g.ok.valueAgreement
  programOrderCausal po := .inl (g.ok.programOrderCausal po)
  directSyncCausal rd rel acq scope := .inl (g.ok.directSyncCausal rd rel acq scope)
  causeTrans := by
    rintro i j k (a|a) (b|b)
    · exact .inl (g.ok.causeTrans a b)
    · exact .inr (Nat.lt_of_le_of_lt (p.rises a) b)
    · exact .inr (Nat.lt_of_lt_of_le a (p.rises b))
    · exact .inr (Nat.lt_trans a b)
  causeIrrefl i loop := g.ok.causeIrrefl i ((p.localCause rfl).mp loop)
  coherenceTyped := g.ok.coherenceTyped
  coherenceTrans := g.ok.coherenceTrans
  coherenceIrrefl := g.ok.coherenceIrrefl
  coherenceTotal := g.ok.coherenceTotal
  causalWritesCoherent a b loc edge :=
    g.ok.causalWritesCoherent a b loc ((p.localCause loc).mp edge)
  initializationCoherent := g.ok.initializationCoherent
  noCommunicationCycle := by
    intro i j f b
    obtain ⟨old,loc⟩ := p.communication b
    exact g.ok.noCommunicationCycle ((p.localCause loc.symm).mp f) old

abbrev graph : Graph := ⟨g.E,g.A,g.p,p.x,p.valid⟩

def lift {E A : Type} {P : Program E A Nat} (a : Image g P) : Image p.graph P where
  event := a.event
  addr := a.addr
  inj := a.inj
  separate := a.separate
  typed := a.typed
  located := a.located
  stores := a.stores
  init := a.init
  ordered h := .inl (a.ordered h)
  release := a.release
  acquire := a.acquire
  scope := a.scope
  cover := a.cover

#assert_proof_axioms communication
#assert_proof_axioms valid
#print axioms valid
end Order
end Q1.Progress.Output.Dispatch
