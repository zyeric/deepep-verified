import DualLink
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Frame
variable {b : Frame} {x y : Body} {X : Execution Node Nat}

-- Projection can only return the original query as a fallback, never
-- a different data or credit store.
theorem recover {u w : Op} (ne : u ≠ w) (r : (right X).readsFrom u = w) :
    X.readsFrom (.dense u) = .dense w := by
  unfold right at r
  cases eq : X.readsFrom (.dense u) <;> simp [eq] at r <;> first | exact congrArg _ r | contradiction

namespace Valid
variable (h : b.Valid)
include h

-- Recover exact data and reverse credits from delivery and observed
-- counters, without postulating either read source or a timestamp.
theorem sound (ok : Consistent (b.program x y) X)
    (run : b.p.Complete x (left X))
    (path : b.s.FitsRun b.s.payload y (right X))
    (rounds : b.Rounds X)
    (data : ∀ j c, b.Transport x y X j c) : b.Joint x y X := by
  refine ⟨ok,run,path,rounds,h.dense.received h.inputs path,data,?_⟩
  intro j v
  have hi := h.bound j
  have safe := h.dense.safe path j hi v
  have tr := data j v.col
  have deliver := h.dense.delivered path j hi v
  have step := ok.causeTrans tr.2.2.2.2.1 tr.2.2.2.2.2.1
  refine ⟨recover (by intro e;cases e) safe.2.1.1,
    safe.2.1.2.trans tr.2.2.2.2.2.2.1,ok.causeTrans step deliver,
    path.2.2.depart j hi v,?_⟩
  intro k lt slot hk
  obtain ⟨_,_,_,_,rf,read,credit,uses⟩ := safe.2.2.2 k lt slot (h.dims.1.symm ▸ hk)
  exact ⟨recover (by intro e;cases e) rf,read,credit,uses⟩

theorem common (e : b.Joint x y X) {j : Nat} (hj : j < 26) :
    ∃ z : Fin 128, b.src z = b.p.src j ∧ b.q z = b.p.q j ∧
      ∀ w : Fin 384, let c := (Use.x w).col
        (left X).readsFrom (b.p.fetch j c) = b.wire z c ∧
        X.readsFrom (.pull z c) = .base (b.wire z c) ∧
        X.readValue (.dense (.load z (.x w))) = X.readValue (.base (Map.consume j (.x w))) := by
  have lo := (h.sparse.line j hj).1
  let i := b.atWire (b.p.src j) (b.p.q j)
  have matchWire : b.rev (b.p.src j) (b.p.q j) := h.covers _ ⟨_,lo⟩
  obtain ⟨bound,src,id⟩ := matchWire
  let z : Fin 128 := ⟨i,bound⟩
  refine ⟨z,src,id,?_⟩
  intro w
  let c := (Use.x w).col
  have addr : b.wire z c = .aux (.write (.wire (b.p.src j) c) (b.p.q j)) := by
    unfold wire;rw [show b.src z = _ from src,show b.q z = _ from id]
  have tr := e.transfer z c
  obtain ⟨_,a,d,_,_,_,u,_⟩ := e.sparse.word j hj w
  refine ⟨u.1.trans addr.symm,tr.2.1.1,?_⟩
  have same := tr.2.1.2
  rw [addr] at same
  exact (e.current z (.x w)).2.1.trans
    ((same.trans u.2.symm).trans (a.trans d))

#assert_proof_axioms common
#assert_proof_axioms sound
end Valid
end Frame
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
