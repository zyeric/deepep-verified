import DualClock
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Frame
variable (b : Frame)
def ring (old : Body) : Execution Op Nat :=
  { b.s.run b.s.payload old b.seed with cause := fun u v => b.time u < b.time v }
end Frame

namespace Frame.Valid
variable {b : Frame} (h : b.Valid)
include h

theorem ringOK (old : Body) : b.s.FitsRun b.s.payload old (b.ring old) := by
  have ok := h.dense.consistent h.pick b.s.payload old
  have edges := h.dense.edges h.pick b.s.payload old
  refine ⟨?_,(h.dense.realize b.s.payload old h.pick).2.1,?_⟩
  · refine {
      rfIsWrite := ok.rfIsWrite
      rfSameAddress := ok.rfSameAddress
      valueAgreement := ok.valueAgreement
      programOrderCausal := ?_
      directSyncCausal := fun rd _ _ _ => h.legal rd
      causeTrans := Nat.lt_trans
      causeIrrefl := fun _ => Nat.lt_irrefl _
      coherenceTyped := ok.coherenceTyped
      coherenceTrans := ok.coherenceTrans
      coherenceIrrefl := ok.coherenceIrrefl
      coherenceTotal := ok.coherenceTotal
      causalWritesCoherent := ?_
      initializationCoherent := ok.initializationCoherent
      noCommunicationCycle := ?_ }
    · intro u v po
      have lt := h.dense.localOrder h.pick po
      cases po <;> exact Nat.mul_lt_mul_of_pos_left lt (by decide : 0<100)
    · intro u v wu wv eq lt
      rcases Nat.lt_trichotomy (b.s.stamp b.seed u) (b.s.stamp b.seed v) with l|t|g
      · exact ok.causalWritesCoherent wu wv eq l
      · obtain rfl := h.dense.distinct h.pick wu wv eq t
        exact False.elim (Nat.lt_irrefl _ lt)
      · exact False.elim (Nat.lt_asymm lt (h.sameClock wv wu eq.symm g))
    · intro u v lt rel
      cases rel with
      | readsFrom rd => exact Nat.lt_asymm lt (h.legal rd)
      | fromRead rd co =>
        have later := h.dense.future h.pick rd co.2.1 co.2.2.1 co.2.2.2
        change b.time u < b.time v at lt
        rw [ordinary rd] at lt
        exact Nat.lt_asymm lt (Nat.lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_left later (by decide : 0<100)) (h.delay co.2.1))
  · constructor
    · intro j hj c
      change b.write j < 100*(100*b.s.post (b.s.own j))
      have := h.placed hj
      omega
    · intro j hj v
      exact Nat.mul_lt_mul_of_pos_left (edges.ready j hj v) (by decide : 0<100)
    · intro j hj v
      exact Nat.mul_lt_mul_of_pos_left (edges.depart j hj v) (by decide : 0<100)
    · intro j lo hj c
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (edges.reserve j lo hj c)
        (by decide : 0<100)) (h.placed hj).1

#assert_proof_axioms ringOK
end Frame.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
