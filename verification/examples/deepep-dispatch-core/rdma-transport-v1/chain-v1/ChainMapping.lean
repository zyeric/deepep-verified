import ChainPublished
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

namespace Channel.Joint
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch (Cmd Inst)
variable {a : Channel} {ch : D} {p : a.Packing} {h : a.Valid} (z : a.Joint h ch p)

-- Reverse projection for an active receiver instruction on the same
-- execution as the observed scan and the actual RDMA lookup.
theorem reverse (r : Reader) (img : Q.Image) (port : Q.Port) (j : (a.queue r).I)
    (l : Lane) (cmd : Cmd) (u : Inst)
    (op : Q.occurs img port (a.path r).out.record.p j l cmd u) :
    let x := a.selectedAt r j
    (a.path r).out.record.rows[j.val]? = some (Q.stamp (a.queue r) j) ∧
    (∀ k, a.selectedAt r k=x → k=j) ∧
    (∀ b, z.flow.payload h r j b = p.value x.1 x.2 b) ∧
    ∀ i, i < u.width →
      Q.links (Q.Record.valid (h.route r).sample.1) (z.e r) j l cmd i := by
  have ok := (h.route r).sample
  have run := (Q.Tma.Edges.localRun ((z.flow.reduce h r _ _).mp (z.ready r))).run ok.2.2
  exact ⟨ok.1.2.2.2.2.2.2.2 j,fun k eq => (h.route r).distinct k j eq,
    congrFun (z.flow.capture h r j),run.reverseByte (Q.Record.prefixOK ok.1) img port j l cmd u op⟩

-- Choose both traces together. In particular, the physical source and
-- observed service cut refer to the same transfer, including padding.
theorem matched (m : Hits) (phase : a.phases m) (r : Reader) :
    ∃ (tx : Q.Tma.Trace (a.queue r) 1584) (rx : Q.Tma.Trace (a.queue r) 1536),
      tx.Good ∧ rx.Good ∧ ∀ j : (a.queue r).I,
        let x := a.selectedAt r j
        (tx.incoming j).source = Walk.offset ch a.capacity x.1 x.2 ∧
        (tx.outgoing j).copy.destination = (rx.incoming j).source ∧
        (rx.outgoing j).copy.destination = 1536*(a.queue r).row j ∧
        (∀ b, b ∈ tx.serviced j ∧ z.flow.c.atHit r j b < z.flow.c.done r j) ∧
        z.flow.c.done r j < a.paid r j ∧
        (∀ l, tx.observed l j = j.val ∧ rx.observed l j = j.val ∧
          (rowAt a m r j).fwdPhase = tx.parity l j.val ∧
          (rowAt a m r j).rxPhase = rx.parity l j.val) := by
  have v := z.ready r
  obtain ⟨tx,_,pipe,clock,pos,_⟩ := v.issued
  obtain ⟨rx,_,other,_,addr⟩ := v.rx
  refine ⟨tx,rx,pipe.good,other.good,?_⟩
  intro j
  refine ⟨(pos j).1,(pos j).2.2.trans (addr j).1.symm,(addr j).2.2,
    fun b => ⟨(pipe.good.transaction j).2.2.1 b,
      clock.embed j j (.src b) .full (pipe.through j b)⟩,
    clock.report j (pipe.finish j),?_⟩
  intro l
  have obs := (phase r).2 j
  obtain ⟨_,fw,_,u,_⟩ := pipe.good.generation j l
  obtain ⟨_,rc,_,v,_⟩ := other.good.generation j l
  exact ⟨fw,rc,obs.2.2.1.trans u.symm,obs.2.2.2.2.1.trans v.symm⟩

#assert_proof_axioms matched
#assert_proof_axioms reverse
end Channel.Joint
end CommVerify.DeepEP.Normal.Chain
