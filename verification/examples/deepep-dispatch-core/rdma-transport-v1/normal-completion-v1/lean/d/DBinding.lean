import DHybrid

/-! A total Direct.Binding read back through the original receiver's
actual emitted address. This projection joins three unmodified cell
stages to the actual host observer in a graph fixed in advance. -/
namespace Q1.Progress.Output.Dispatch.Live
open CommVerify.DeepEP.Normal CommVerify.EventGraph
open Stack (output)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {d : D}
    (o : Observers z) {m : Direct.Map v d n g.E g.A}
    (h : Direct.Binding v n (u.bytes d) g.p g.x m)

include h
theorem links : Direct.Edges g.p g.x (mapping o m) where
  supply x t l s := by
    cases s with
    | output f => exact (o.ordered d).sync x f
    | rdma f => exact h.edges.supply x t l (.rdma f)
    | slot a => exact h.edges.supply x t l (.slot a)
    | tile w => exact h.edges.supply x t l (.tile w)
  rdma := h.edges.rdma
  nvl := h.edges.nvl
  tile := h.edges.tile

theorem operations (cut : Cut v n) :
    Direct.Operations g.p g.x (mapping o m) (u.bytes d) where
  pack := h.operations.pack
  copy := h.operations.copy
  fill := h.operations.fill
  emit x f := by
    have read := g.ok.valueAgreement (h.cells.fetch x f)
    rw [(h.prefix x).values.source] at read
    have same := (active z cut x f).2.2.2.2.trans
      (((h.prefix x).values.output f).symm.trans read)
    exact same.trans (h.operations.emit x f)

theorem memory (cut : Cut v n) (sep : Unique z d) (apart : Apart z d m) :
    Direct.Memory cut.cold g.p g.x (mapping o m) where
  rdma f := by
    have e := h.cells.rdma f
    exact ⟨e.reader,e.writer,e.regular,e.load,e.store,e.cover⟩
  slot a := by
    have e := h.cells.slot a
    exact ⟨e.reader,e.writer,e.regular,e.load,e.store,e.cover⟩
  tile w := by
    have e := h.cells.tile w
    exact ⟨e.reader,e.writer,e.regular,e.load,e.store,e.cover⟩
  fetch x f := ((o.ordered d).cell x f).read
  destination x f := ((o.ordered d).cell x f).address.trans (shares o m x f).symm
  emit x f := (active z cut x f).1
  regular x f := (active z cut x f).2.1
  stores x f := by
    obtain ⟨lane,_⟩ := h.cells.stores x f
    exact ⟨lane,x.item.row B d x.r,(h.prefix x).index lane,
      (active z cut x f).2.2.1.trans (shares o m x f).symm⟩
  unique := placed o m sep apart h
  writers := writers o m cut h

theorem binding (cut : Cut v n) (sep : Unique z d) (apart : Apart z d m) :
    Direct.Binding v n (u.bytes d) g.p g.x (mapping o m) :=
  ⟨cut.cold,g.ok,memory o h cut sep apart,links o h,operations o h cut⟩

#assert_proof_axioms links
#assert_proof_axioms operations
#assert_proof_axioms memory
#assert_proof_axioms binding
#print axioms binding
end Q1.Progress.Output.Dispatch.Live
