import ActiveOutput
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

namespace Sink
open Four
variable {rs : List Row} (h : aligned rs) (e : A → Nat)

include h in
theorem uniqueStore {u v : Event rs} (wu : mode u = .write) (wv : mode v = .write)
    (eq : address u = address v) (t : atTime u = atTime v) : u = v := by
  cases u <;> cases v <;> try contradiction
  all_goals simp only [address,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at eq
  all_goals try contradiction
  · exact congrArg Event.ring (Four.inject wu wv eq (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 10) t))
  · rw [once h eq.1,eq.2]

include h in
theorem after {u w : Event rs} (rd : mode u = .read) (wr : mode w = .write)
    (eq : address (writer u) = address w) (gt : atTime (writer u) < atTime w) : atTime u < atTime w := by
  cases u <;> cases w <;> try contradiction
  all_goals simp only [writer,address,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at eq
  all_goals try contradiction
  · exact Nat.mul_lt_mul_of_pos_left (later rd wr eq (Nat.lt_of_mul_lt_mul_left gt)) (by decide)
  · simp only [writer,atTime,once h eq.1,eq.2] at gt
    exact False.elim (Nat.lt_irrefl _ gt)

include h in
theorem consistent : Consistent (program e rs) (run e rs) where
  rfIsWrite rd := (valid h rd).1
  rfSameAddress rd := (valid h rd).2.1
  valueAgreement _ := rfl
  programOrderCausal := by
    intro a b edge
    cases a <;> cases b <;> try contradiction
    · exact Nat.mul_lt_mul_of_pos_left edge.2 (by decide)
    · rename_i i a j b
      change i = j ∧ ∃ k, a = .id k ∧ b = .wt k at edge
      obtain ⟨rfl,k,rfl,rfl⟩ := edge
      change 10*first i+62 < 10*first i+66;omega
    · exact (by decide : 70001 < 70002)
  directSyncCausal rd _ _ _ := (valid h rd).2.2
  causeTrans := Nat.lt_trans
  causeIrrefl _ := Nat.lt_irrefl _
  coherenceTyped c := ⟨c.1,c.2.1,c.2.2.1⟩
  coherenceTrans a b := ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,Nat.lt_trans a.2.2.2 b.2.2.2⟩
  coherenceIrrefl _ c := Nat.lt_irrefl _ c.2.2.2
  coherenceTotal := by
    intro u v a b eq ne
    rcases Nat.lt_trichotomy (atTime u) (atTime v) with lt|same|lt
    · exact .inl ⟨a,b,eq,lt⟩
    · exact False.elim (ne (uniqueStore h a b eq same))
    · exact .inr ⟨b,a,eq.symm,lt⟩
  causalWritesCoherent a b eq c := ⟨a,b,eq,c⟩
  initializationCoherent := by
    intro u v w wr eq init other
    refine ⟨w,wr,eq,?_⟩
    cases u <;> cases v <;> try contradiction
    rename_i a b
    have old := (ok (body rs) e).initializationCoherent (a:=a) (b:=b) w wr
      (Sum.inl.inj eq) init other
    exact Nat.mul_lt_mul_of_pos_left old.2.2.2 (by decide)
  noCommunicationCycle := by
    intro u v ab comm
    cases comm with
    | readsFrom rd => exact Nat.lt_asymm ab (valid h rd).2.2
    | fromRead rd co => exact Nat.lt_asymm ab (after h rd co.2.1 co.2.2.1 co.2.2.2)

#assert_proof_axioms consistent
end Sink
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
