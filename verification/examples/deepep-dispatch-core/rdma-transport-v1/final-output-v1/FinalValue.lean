import FinalScatter
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

def expected (b : Frame) (j : J) (k : K) :=
  let a := b.p.inputs (b.src j) (b.q j) k
  let localId := Pack.localize 30 2 a.1
  (localId, Pack.filterWeight localId a.2)

def cells (b : Frame) (j : J) :=
  let r := b.s.row j
  r.pre = (Phase.clean j).parity ∧ r.after = (Phase.clean (j.val+1)).parity ∧
  ∀ early, Phase.hit 1536 (List.finRange 1536) early (Phase.clean j) =
    some (Phase.clean (j.val+1))

structure Correct (b : Frame) (X : History) (j : J) : Prop where
  located : ∀ l, scatter X j l = dst b j
  distinct : ∀ i l r, scatter X i l = scatter X j r → i = j
  target : dst b j = 128*(b.src j).val + (64+b.q j) ∧ 64 ≤ dst b j % 128 ∧ dst b j < 256
  generation : cells b j
  current : ∀ u, X.readsFrom (load j u) = embed (.dense (.put j u.col))
  source : ∀ p, X.readsFrom (fetch j p) = item j p ∧ X.cause (item j p) (fetch j p)
  tile : ∀ w, ∀ i : J, j.val < i.val → ∀ d, X.cause (fetch j (.tile w)) (item i (.tile d))
  x : ∀ w, sink X j (.x w) = X.readValue (load j (.x w)) ∧
    sink X j (.x w) = Fused.Plan.archiveWord (8*(b.src j).val) (64+b.q j) w.val
  metadata : ∀ l, ∀ m, sink X j (.header m) = X.readValue (load j (.header l m)) ∧
    sink X j (.header m) = if m.val = 0 then (b.src j).val else Map.mask (b.src j) (b.q j)
  columns : ∀ k, (sink X j (.id k),sink X j (.wt k)) = expected b j k ∧
    ((BitVec.ofNat 32 (X.readValue (load j (.idx k)))).signExtend 64).toNat =
      (b.p.inputs (b.src j) (b.q j) k).1
  writes : ∀ a, X.cause (item j (.out a)) (pay b j) ∧
    X.cause (item j (.out a)) (add .finish) ∧ X.cause (add .finish) (fetch j (.out a))

namespace Run
variable {b : Frame} {x y : Body} {z : Old} {v : Values} {X : History} (e : Run b x y z v X)
include e

theorem correct (h : Profile b) (j : J) : Correct b X j := by
  have L := h.toLayout
  have hj := h.valid.bound j
  obtain ⟨hi,lo,targets⟩ := token L j
  obtain ⟨words,headers,values⟩ := e.joint.arrived j hj
  obtain ⟨_,_,_,_,mask,args,_⟩ := h.valid.fits j
  have phase := h.valid.dense.receivePhase j hj
  refine ⟨e.row h j,?_,targets,
    ⟨(phase true).1,(phase true).2.1,fun t => (phase t).2.2⟩,
    e.loadSource j,fun p => ⟨e.source L j p,e.delivered j p⟩,
    fun w _ lt d => e.retired lt w d,?_,?_,?_,?_⟩
  · intro i l r eq
    rw [e.row h,e.row h] at eq
    exact L.inject eq
  · intro w
    refine ⟨e.word L j w,(e.word L j w).trans ?_⟩
    have val := words w
    rw [hi,lo] at val
    exact val
  · intro l m
    have field (r : Fin 32) : X.readValue (load j (.header r m)) =
        if m.val = 0 then (b.src j).val else Map.mask (b.src j) (b.q j) := by
      rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
      · exact (headers r).1.trans hi
      · exact (headers r).2.trans mask
    have val := (e.read L j (.out (.header m))).trans (field 0)
    exact ⟨val.trans (field l).symm,val⟩
  · intro k
    have dataEq := (values k).2
    rw [h.valid.dims.2.2.2,args] at dataEq
    have sign := (values k).1
    rw [args] at sign
    exact ⟨(Prod.ext (e.read L j (.out (.id k))) (e.read L j (.out (.wt k)))).trans dataEq,sign⟩
  · intro a
    have paid := e.ok.causeTrans (e.flow.joined j a) (e.flow.refund j)
    exact ⟨paid,e.ok.causeTrans paid (e.flow.returned j),e.flow.next j a⟩

#assert_proof_axioms correct
end Run
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
