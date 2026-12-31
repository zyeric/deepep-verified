import PulseEdges
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Shape.Valid
variable {s : Shape} (h : s.Valid)
include h

variable {f : Nat → Nat} (pick : s.Picks f)
include pick

theorem distinct {a b} (wa : s.access a = .write) (wb : s.access b = .write)
    (addr : a.cell = b.cell) (time : s.stamp f a = s.stamp f b) : a = b := by
  rcases s.writes wa with ⟨i,rfl,hi⟩|⟨i,rfl,pi⟩|⟨i,c,rfl⟩|⟨i,c,rfl,hi⟩ <;>
    rcases s.writes wb with ⟨j,rfl,hj⟩|⟨j,rfl,pj⟩|⟨j,b,rfl⟩|⟨j,b,rfl,hj⟩ <;>
    simp only [Op.cell,stamp,Cell.slot.injEq] at addr time <;> try contradiction
  · rcases Nat.lt_trichotomy i j with lt|rfl|gt
    · have := h.next lt hj;have := h.bounds j hj;omega
    · rfl
    · have := h.next gt hi;have := h.bounds i hi;omega
  · rcases Nat.lt_trichotomy i j with lt|rfl|gt
    · have := h.heads pi pj lt;omega
    · rfl
    · have := h.heads pj pi gt;omega
  · rw [Fin.ext addr.1,addr.2]
  · rcases Nat.lt_trichotomy i j with lt|rfl|gt
    · have := h.putMono pick lt addr.1 hj;omega
    · rw [addr.2]
    · have := h.putMono pick gt addr.1.symm hi;omega

theorem consistent (x old : Body) : Consistent (s.program x old) (s.run x old f) where
  rfIsWrite rd := (h.legal pick rd).1
  rfSameAddress rd := (h.legal pick rd).2.1
  valueAgreement _ := rfl
  programOrderCausal po := h.localOrder pick po
  directSyncCausal rd _ _ _ := (h.legal pick rd).2.2
  causeTrans := Nat.lt_trans
  causeIrrefl _ := Nat.lt_irrefl _
  coherenceTyped c := ⟨c.1,c.2.1,c.2.2.1⟩
  coherenceTrans a b := ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,Nat.lt_trans a.2.2.2 b.2.2.2⟩
  coherenceIrrefl _ c := Nat.lt_irrefl _ c.2.2.2
  coherenceTotal := by
    intro u v a b eq ne
    rcases Nat.lt_trichotomy (s.stamp f u) (s.stamp f v) with lt|same|lt
    · exact .inl ⟨a,b,eq,lt⟩
    · exact False.elim (ne (h.distinct pick a b eq same))
    · exact .inr ⟨b,a,eq.symm,lt⟩
  causalWritesCoherent a b eq c := ⟨a,b,eq,c⟩
  initializationCoherent := by
    intro u v wu wv eq init other
    refine ⟨wu,wv,eq,?_⟩
    rcases s.writes wu with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl⟩|⟨_,_,rfl,_⟩ <;> try contradiction
    rcases s.writes wv with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl⟩|⟨j,_,rfl,hj⟩
    · cases eq
    · cases eq
    · exact False.elim (other trivial)
    · change 0 < s.tx j;have := h.txBounds j hj;omega
  noCommunicationCycle := by
    intro u v ab comm
    cases comm with
    | readsFrom rd => exact Nat.lt_asymm ab (h.legal pick rd).2.2
    | fromRead rd co => exact Nat.lt_asymm ab (h.future pick rd co.2.1 co.2.2.1 co.2.2.2)

#assert_proof_axioms consistent
end Shape.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
