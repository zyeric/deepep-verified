import W2POThin
import DAssemble

/-! Optional alternative B assembly. Keep each byte-plane and receiver
graph and all of its operations. Replace the all-to-all inter-component
tier by the least closure of the per-selected-item ingress-to-put facts.
No cross-component PO is used for this operation. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse
open CommVerify.DeepEP.Normal CommVerify.EventGraph
open Reference (Parts Component)
open _root_.W2.Mask (Family)
set_option maxRecDepth 32768
set_option maxHeartbeats 3400000

variable {p : D → Safe.Plan} (t : Parts p)

abbrev raw : Graph := Union.graph (Parts.family t) (fun _ => 0)

def ceiling : Order (raw t) where
  level e := Reference.level e.1
  rises := by
    rintro i j (lt|same)
    · exact False.elim (Nat.lt_irrefl 0 lt)
    · cases same
      exact Nat.le_refl _
  localize := by
    intro i j loc lt
    have eq : i.1 = j.1 := congrArg (fun x : Union.A (Parts.family t) => x.1) loc
    change Reference.level i.1 < Reference.level j.1 at lt
    rw [eq] at lt
    exact False.elim (Nat.lt_irrefl _ lt)

variable {t} (norm : Parts.Normalized t)

def sparse : Trim (ceiling t) where
  edge i j := ∃ d r, ∃ e : (p d).Event r, ∃ byte f,
    i = (Parts.capture norm d).ingress e byte ∧
    j = (Parts.capture norm d).ev e.1 r (.put e.2 f)
  bounded := by
    rintro _ _ ⟨d,r,e,byte,f,rfl,rfl⟩
    exact .inr (show 0 < 1 by decide)

theorem internal {k} {i j : (Parts.family t k).E} :
    (sparse norm).x.cause ⟨k,i⟩ ⟨k,j⟩ ↔ (Parts.family t k).x.cause i j := by
  constructor
  · intro h
    rcases (sparse norm).upper h with l|r
    · exact (Union.cause (Parts.family t) (fun _ => 0)).mp l
    · exact False.elim (Nat.lt_irrefl (Reference.level k) r)
  · exact fun h => .keep (.inr (.both h))

theorem projections :
    (sparse norm).graph.p = (Parts.graph t).p ∧
    (sparse norm).x.readsFrom = (Parts.graph t).x.readsFrom ∧
    (sparse norm).x.readValue = (Parts.graph t).x.readValue ∧
    (sparse norm).x.coherence = (Parts.graph t).x.coherence ∧
    ∀ k, ∀ i j : (Parts.family t k).E,
      (sparse norm).x.cause ⟨k,i⟩ ⟨k,j⟩ ↔ (Parts.graph t).x.cause ⟨k,i⟩ ⟨k,j⟩ :=
  ⟨rfl,rfl,rfl,rfl,fun _ _ _ =>
    (internal norm).trans (Union.cause (Parts.family t) Reference.level).symm⟩

def key : Component → D × D
  | .ingress d c _ => (d,c)
  | .queue d c _ => (d,c)

theorem localKey {i j} (h : (sparse norm).x.cause i j) : key i.1 = key j.1 := by
  refine Hull.least (old := (raw t).x.cause) (edge := (sparse norm).edge)
    (fun i j => key i.1 = key j.1) ?_ ?_ (fun _ _ _ a b => a.trans b) h
  · rintro _ _ (lt|same)
    · exact False.elim (Nat.lt_irrefl 0 lt)
    · cases same
      rfl
  · rintro _ _ ⟨_,_,_,_,_,rfl,rfl⟩
    rfl

/-- Every actual pair at different domains or channels witnesses a
strict loss of an irrelevant edge, independently of payload values. -/
theorem strict {d c s d' c' r}
    (i : (Parts.family t (.ingress d c s)).E)
    (j : (Parts.family t (.queue d' c' r)).E) (apart : (d,c) ≠ (d',c')) :
    (Parts.graph t).x.cause ⟨.ingress d c s,i⟩ ⟨.queue d' c' r,j⟩ ∧
    ¬ (sparse norm).x.cause ⟨.ingress d c s,i⟩ ⟨.queue d' c' r,j⟩ :=
  ⟨.inl (show 0 < 1 by decide),fun edge => apart (localKey norm edge)⟩

theorem family (mark : (raw t).E → Nat → Prop) (seen : Nat → (raw t).E → Prop) :
    Family (raw t).p (sparse norm).x mark seen ↔
    Family (raw t).p (raw t).x mark seen ∧
    (∀ k d r, ∀ j : (p d).Event r, ∀ byte f,
       seen k ((Parts.capture norm d).ev j.1 r (.put j.2 f)) →
       seen k ((Parts.capture norm d).ingress j byte)) := by
  refine ((sparse norm).family_old_program mark seen).trans (and_congr Iff.rfl ?_)
  constructor
  · intro h k d r j byte f
    exact h k _ _ ⟨d,r,j,byte,f,rfl,rfl⟩
  · rintro h k _ _ ⟨d,r,j,byte,f,rfl,rfl⟩
    exact h k d r j byte f

def image (k : Component) : Image (sparse norm).graph (Parts.family t k).p :=
  let u := Union.incl (Parts.family t) (fun _ => 0) k
  { event := u.event
    addr := u.addr
    inj := u.inj
    separate := u.separate
    typed := u.typed
    located := u.located
    stores := u.stores
    init := u.init
    ordered h := .keep (u.ordered h)
    release := u.release
    acquire := u.acquire
    scope := u.scope
    cover := u.cover }

theorem exactRun (k : Component)
    (other : ∀ e, (Parts.family t k).p.access e ≠ .read →
      (Parts.family t k).x.readsFrom e = e) :
    (image norm k).localRun = (Parts.family t k).x := by
  let m := image norm k
  have rf : m.localRun.readsFrom = (Parts.family t k).x.readsFrom := by
    funext e
    by_cases rd : (Parts.family t k).p.access e = .read
    · exact m.inj (m.actual rd)
    · simp only [Image.localRun,dite_eq_right rd,other e rd]
  have co : m.localRun.coherence = (Parts.family t k).x.coherence :=
    funext fun _ => funext fun _ => propext (Union.same (Parts.family t))
  have cause : m.localRun.cause = (Parts.family t k).x.cause :=
    funext fun _ => funext fun _ => propext (internal norm)
  change Execution.mk m.localRun.readsFrom (Parts.family t k).x.readValue m.localRun.coherence
    m.localRun.cause = (Parts.family t k).x
  rw [rf,co,cause]

#assert_proof_axioms ceiling
#assert_proof_axioms sparse
#assert_proof_axioms internal
#assert_proof_axioms projections
#assert_proof_axioms localKey
#assert_proof_axioms strict
#assert_proof_axioms family
#assert_proof_axioms image
#assert_proof_axioms exactRun
#print axioms projections
#print axioms strict
#print axioms family
end Q1.Progress.Output.Dispatch.W2PO.Sparse
