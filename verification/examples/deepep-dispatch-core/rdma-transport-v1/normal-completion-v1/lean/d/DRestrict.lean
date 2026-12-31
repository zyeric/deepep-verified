import CommVerify.EventGraph
import CommVerify.ProofAudit

/-! Read a subprogram from one fixed execution. In particular the caller
does not nominate a source for any data load. Other components may share
an address only if all conflicting writes are in the chosen image. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.EventGraph

structure Graph where
  E : Type
  A : Type
  p : Program E A Nat
  x : Execution E Nat
  ok : Consistent p x

structure Image (g : Graph) {E A : Type} (p : Program E A Nat) where
  event : E → g.E
  addr : A → g.A
  inj : ∀ {a b}, event a = event b → a = b
  separate : ∀ {a b}, addr a = addr b → a = b
  typed : ∀ a, g.p.access (event a) = p.access a
  located : ∀ a, g.p.address (event a) = addr (p.address a)
  stores : ∀ w, p.access w = .write → g.p.writeValue (event w) = p.writeValue w
  init : ∀ a, g.p.initializes (event a) ↔ p.initializes a
  ordered : ∀ {a b}, p.programOrder a b → g.x.cause (event a) (event b)
  release : ∀ {a}, p.release a → g.p.release (event a)
  acquire : ∀ {a}, p.acquire a → g.p.acquire (event a)
  scope : ∀ {a b}, p.scopeCompatible a b → g.p.scopeCompatible (event a) (event b)
  cover : ∀ a w, g.p.access w = .write → g.p.address w = addr (p.address a) →
    ∃ b, event b = w

namespace Image
variable {g : Graph} {E A : Type} {p : Program E A Nat} (m : Image g p)

theorem reader {r} (h : p.access r = .read) : g.p.access (m.event r) = .read :=
  (m.typed r).trans h

theorem writer {w} (h : p.access w = .write) : g.p.access (m.event w) = .write :=
  (m.typed w).trans h

theorem reflected {a b} (h : g.p.address (m.event a) = g.p.address (m.event b)) :
    p.address a = p.address b :=
  m.separate ((m.located a).symm.trans (h.trans (m.located b)))

theorem shared {a b} (h : p.address a = p.address b) :
    g.p.address (m.event a) = g.p.address (m.event b) :=
  (m.located a).trans ((congrArg m.addr h).trans (m.located b).symm)

theorem found {r} (hr : p.access r = .read) :
    ∃ w, m.event w = g.x.readsFrom (m.event r) :=
  m.cover r _ (g.ok.rfIsWrite (m.reader hr))
    ((g.ok.rfSameAddress (m.reader hr)).trans (m.located r))

noncomputable def localRun : Execution E Nat where
  readsFrom r := if h : p.access r = .read then Classical.choose (m.found h) else r
  readValue r := g.x.readValue (m.event r)
  coherence u v := g.x.coherence (m.event u) (m.event v)
  cause u v := g.x.cause (m.event u) (m.event v)

theorem actual {r} (h : p.access r = .read) :
    m.event (m.localRun.readsFrom r) = g.x.readsFrom (m.event r) := by
  simp only [localRun,dite_eq_left h]
  exact Classical.choose_spec (m.found h)

theorem written {r} (h : p.access r = .read) :
    p.access (m.localRun.readsFrom r) = .write := by
  rw [← m.typed,m.actual h]
  exact g.ok.rfIsWrite (m.reader h)

theorem communication {a b} (h : Communication p m.localRun a b) :
    Communication g.p g.x (m.event a) (m.event b) := by
  cases h with
  | readsFrom hr =>
    rw [m.actual hr]
    exact .readsFrom (m.reader hr)
  | fromRead hr co =>
    apply Communication.fromRead (m.reader hr)
    rw [← m.actual hr]
    exact co

theorem consistent : Consistent p m.localRun := by
  constructor
  · exact fun hr => m.written hr
  · intro r hr
    apply m.reflected
    rw [m.actual hr]
    exact g.ok.rfSameAddress (m.reader hr)
  · intro r hr
    change g.x.readValue (m.event r) = _
    rw [g.ok.valueAgreement (m.reader hr),← m.actual hr,m.stores _ (m.written hr)]
  · exact fun h => m.ordered h
  · intro r hr rel acq sc
    have t := g.ok.directSyncCausal (m.reader hr)
    rw [← m.actual hr] at t
    exact t (m.release rel) (m.acquire acq) (m.scope sc)
  · exact fun ab bc => g.ok.causeTrans ab bc
  · exact fun a => g.ok.causeIrrefl _
  · intro a b hab
    obtain ⟨wa,wb,eq⟩ := g.ok.coherenceTyped (show g.x.coherence (m.event a) (m.event b) from hab)
    exact ⟨(m.typed a).symm.trans wa,(m.typed b).symm.trans wb,m.reflected eq⟩
  · exact fun ab bc => g.ok.coherenceTrans ab bc
  · exact fun a => g.ok.coherenceIrrefl _
  · intro a b wa wb loc ne
    exact g.ok.coherenceTotal (m.writer wa) (m.writer wb) (m.shared loc) (fun e => ne (m.inj e))
  · exact fun wa wb loc edge => g.ok.causalWritesCoherent (m.writer wa) (m.writer wb)
      (m.shared loc) edge
  · intro a b wa wb loc ia ib
    exact g.ok.initializationCoherent (m.writer wa) (m.writer wb) (m.shared loc)
      ((m.init a).mpr ia) (fun h => ib ((m.init b).mp h))
  · exact fun edge comm => g.ok.noCommunicationCycle edge (m.communication comm)

theorem fromLocal {r w} (read : p.access r = .read) (localRF : m.localRun.readsFrom r = w) :
    g.x.readsFrom (m.event r) = m.event w :=
  (m.actual read).symm.trans (congrArg _ localRF)

#assert_proof_axioms actual
#assert_proof_axioms consistent
#assert_proof_axioms fromLocal
#print axioms consistent
end Image
end Q1.Progress.Output.Dispatch
