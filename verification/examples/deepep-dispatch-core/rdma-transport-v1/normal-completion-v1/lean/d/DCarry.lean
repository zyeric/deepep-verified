import DOrder
import DHost

/-! The order extension keeps the program and RF. Transfer the
synchronization derivations by their original links. -/
namespace Q1.Progress.Output.Dispatch.Order
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2200000
variable {g : Graph} (p : Order g)
    {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    {m : Direct.Map v d n g.E g.A} {a : Direct.Bytes B d}

theorem link {e f} (h : Direct.Link g.p g.x e f) : Direct.Link g.p p.x e f := by
  induction h with
  | localOrder o => exact .localOrder o
  | synchronize l rd rf rel acq scope r => exact .synchronize l rd rf rel acq scope r
  | trans _ _ l r => exact .trans l r

theorem memory {cold} (h : Direct.Memory cold g.p g.x m) :
    Direct.Memory cold g.p p.x m where
  rdma := h.rdma
  slot := h.slot
  tile := h.tile
  fetch := h.fetch
  destination := h.destination
  emit := h.emit
  regular := h.regular
  stores := h.stores
  unique := h.unique
  writers := h.writers

theorem edges (h : Direct.Edges g.p g.x m) : Direct.Edges g.p p.x m where
  supply y l path t := p.link (h.supply y l path t)
  rdma y z l j q w c s slot lt f := p.link (h.rdma y z l j q w c s slot lt f)
  nvl y z l j q w c r slot lt u := p.link (h.nvl y z l j q w c r slot lt u)
  tile y z l j q w c r lt b := p.link (h.tile y z l j q w c r lt b)

theorem binding (h : Direct.Binding v n a g.p g.x m) :
    Direct.Binding v n a g.p p.x m :=
  ⟨h.cold,p.valid,p.memory h.cells,p.edges h.edges,
    h.operations.pack,h.operations.copy,h.operations.fill,h.operations.emit⟩

theorem reader {host : DHost.Host g.E} (h : DHost.Reader g.p g.x m host) :
    DHost.Reader g.p p.x m host where
  cell := h.cell
  sync x f := p.link (h.sync x f)

#assert_proof_axioms link
#assert_proof_axioms memory
#assert_proof_axioms edges
#assert_proof_axioms binding
#assert_proof_axioms reader
#print axioms binding
end Q1.Progress.Output.Dispatch.Order
