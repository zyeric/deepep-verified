import DUnion
import DHostMap

/-! A tagged union preserves both programs and executions, including all
writer candidates. This constructs one reference graph only. Addresses
in different components are disjoint; they are never identified silently. -/
namespace Q1.Progress.Output.Dispatch.Union
open CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 1900000
variable {I E₀ A₀ : Type} (F : I → Graph) (rank : I → Nat) (i : I)
    {p₀ : Program E₀ A₀ Nat} {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}

def child (m : Image (F i) p₀) : Image (graph F rank) p₀ where
  event e := ⟨i,m.event e⟩
  addr a := ⟨i,m.addr a⟩
  inj h := m.inj (eq_of_heq (Sigma.mk.inj h).2)
  separate h := m.separate (eq_of_heq (Sigma.mk.inj h).2)
  typed e := m.typed e
  located e := congrArg (Sigma.mk i) (m.located e)
  stores e := m.stores e
  init e := m.init e
  ordered h := .inr (.both (m.ordered h))
  release h := m.release h
  acquire h := m.acquire h
  scope h := .both (m.scope h)
  cover := by
    rintro a ⟨j,w⟩ wr loc
    have ji : j = i := congrArg Sigma.fst loc
    subst j
    obtain ⟨e,eq⟩ := m.cover a w wr (eq_of_heq (Sigma.mk.inj loc).2)
    exact ⟨e,congrArg (Sigma.mk i) eq⟩

def inclusion : DHost.Inclusion (F i) (graph F rank) where
  keep e := (⟨i,e⟩ : E F)
  image m := child F rank i m
  event _ _ := rfl
  source _ := rfl
  value _ := rfl
  co l r := same F (rel := fun j => (F j).x.coherence) (i := i) (x := l) (y := r)
  cause l r := cause F rank (i := i) (a := l) (b := r)

def mapping (m : Direct.Map v d n (F i).E (F i).A) : Direct.Map v d n (E F) (A F) :=
  DHost.liftMap (Sigma.mk i) (Sigma.mk i) m

theorem link {a b : (F i).E} (h : Direct.Link (F i).p (F i).x a b) :
    Direct.Link (p F) (x F rank) ⟨i,a⟩ ⟨i,b⟩ := by
  induction h with
  | localOrder ord => exact .localOrder (.both ord)
  | @synchronize lo s r hi left read rf rel acq scope right =>
    have fst : (p F).programOrder ⟨i,lo⟩ ⟨i,s⟩ := .both left
    have snd : (p F).programOrder ⟨i,r⟩ ⟨i,hi⟩ := .both right
    have middle : (p F).scopeCompatible ⟨i,s⟩ ⟨i,r⟩ := .both scope
    exact Direct.Link.synchronize (P := p F) (X := x F rank)
      (s := ⟨i,s⟩) (r := ⟨i,r⟩) fst read (congrArg (Sigma.mk i) rf) rel acq middle snd
  | trans _ _ left right => exact .trans left right

variable {m : Direct.Map v d n (F i).E (F i).A}
def host (h : DHost.Host (F i).E) : DHost.Host (E F) := fun r j f => ⟨i,h r j f⟩

theorem reader {h : DHost.Host (F i).E} (obs : DHost.Reader (F i).p (F i).x m h) :
    DHost.Reader (p F) (x F rank) (mapping F i m) (host F i h) where
  cell y f := ⟨(obs.cell y f).read,congrArg (Sigma.mk i) (obs.cell y f).address⟩
  sync y f := link F rank i (obs.sync y f)

#assert_proof_axioms child
#assert_proof_axioms inclusion
#assert_proof_axioms link
#assert_proof_axioms reader
#print axioms reader
end Q1.Progress.Output.Dispatch.Union
