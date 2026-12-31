import DTag

/-! The tagged graph reuses every event of the supplied whole-cell
execution, with its causal links and every competing write. No serial
replacement trace is used. -/
namespace Q1.Progress.Output.Dispatch.Union
open CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 1900000
variable {I : Type} (F : I → Graph) (rank : I → Nat) (i : I)
    {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
    {m : Direct.Map v d n (F i).E (F i).A} {a : Direct.Bytes B d}

theorem plane {t : Direct.Stage} (h : Direct.Plane (F i).p m t) :
    Direct.Plane (p F) (mapping F i m) t where
  reader := h.reader
  writer := h.writer
  regular := h.regular
  load y := congrArg (Sigma.mk i) (h.load y)
  store y := congrArg (Sigma.mk i) (h.store y)
  cover := by
    rintro y ⟨j,w⟩ wr loc
    have ji : j = i := congrArg Sigma.fst loc
    subst j
    rcases h.cover y w wr (eq_of_heq (Sigma.mk.inj loc).2) with init|⟨z,c,eq⟩
    · exact .inl init
    · exact .inr ⟨z,c,congrArg (Sigma.mk i) eq⟩

theorem memory {cold : v.state 0 = Pair.initial B} (h : Direct.Memory cold (F i).p (F i).x m) :
    Direct.Memory cold (p F) (x F rank) (mapping F i m) where
  rdma f := plane F i (h.rdma f)
  slot u := plane F i (h.slot u)
  tile w := plane F i (h.tile w)
  fetch := h.fetch
  destination y f := congrArg (Sigma.mk i) (h.destination y f)
  emit := h.emit
  regular := h.regular
  stores := by
    intro y f
    obtain ⟨l,k,pos,loc⟩ := h.stores y f
    exact ⟨l,k,pos,congrArg (Sigma.mk i) loc⟩
  unique r s k t f g eq := h.unique r s k t f g (eq_of_heq (Sigma.mk.inj eq).2)
  writers := by
    rintro r k f ⟨j,w⟩ wr loc
    have ji : j = i := congrArg Sigma.fst loc
    subst j
    rcases h.writers r k f w wr (eq_of_heq (Sigma.mk.inj loc).2) with init|⟨z,g,eq⟩
    · exact .inl init
    · exact .inr ⟨z,g,congrArg (Sigma.mk i) eq⟩

theorem edges (h : Direct.Edges (F i).p (F i).x m) :
    Direct.Edges (p F) (x F rank) (mapping F i m) where
  supply y l path t := link F rank i (h.supply y l path t)
  rdma y z l j q w c s slot lt f := link F rank i (h.rdma y z l j q w c s slot lt f)
  nvl y z l j q w c r slot lt u := link F rank i (h.nvl y z l j q w c r slot lt u)
  tile y z l j q w c r lt b := link F rank i (h.tile y z l j q w c r lt b)

theorem binding (h : Direct.Binding v n a (F i).p (F i).x m) :
    Direct.Binding v n a (p F) (x F rank) (mapping F i m) :=
  ⟨h.cold,consistent F rank,memory F rank i h.cells,edges F rank i h.edges,
    h.operations.pack,h.operations.copy,h.operations.fill,h.operations.emit⟩

#assert_proof_axioms plane
#assert_proof_axioms memory
#assert_proof_axioms edges
#assert_proof_axioms binding
#print axioms binding
end Q1.Progress.Output.Dispatch.Union
