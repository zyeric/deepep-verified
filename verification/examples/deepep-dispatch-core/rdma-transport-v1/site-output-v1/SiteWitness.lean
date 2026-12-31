import SiteClock
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

theorem consistent (x : Body) : Consistent (p x) (run x) where
  rfIsWrite h := (valid h).1
  rfSameAddress h := (valid h).2.1
  valueAgreement _ := rfl
  programOrderCausal := by
    intro u v h
    change stamp u < stamp v
    cases h <;> simp only [stamp,delta] <;> omega
  directSyncCausal h _ _ _ := (valid h).2.2
  causeTrans := Nat.lt_trans
  causeIrrefl _ := Nat.lt_irrefl _
  coherenceTyped h := ⟨h.1,h.2.1,h.2.2.1⟩
  coherenceTrans a b := ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,Nat.lt_trans a.2.2.2 b.2.2.2⟩
  coherenceIrrefl _ h := Nat.lt_irrefl _ h.2.2.2
  coherenceTotal := by
    intro u v a b eq ne
    rcases Nat.lt_trichotomy (stamp u) (stamp v) with lt|same|lt
    · exact .inl ⟨a,b,eq,lt⟩
    · exact False.elim (ne (uniqueTime a b eq same))
    · exact .inr ⟨b,a,eq.symm,lt⟩
  causalWritesCoherent a b eq h := ⟨a,b,eq,h⟩
  initializationCoherent := by
    intro u v _ wr _ init other
    refine ⟨by assumption,wr,by assumption,?_⟩
    have at0 : stamp u = 0 := by cases u <;> first | rfl | contradiction
    rw [at0]
    rcases writes wr with ⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
    · exact False.elim (other trivial)
    all_goals simp [stamp] <;> omega
  noCommunicationCycle := by
    intro u v ab comm
    cases comm with
    | readsFrom rd => exact Nat.lt_asymm ab (valid rd).2.2
    | fromRead rd co => exact Nat.lt_asymm ab (late rd co.2.1 co.2.2.1 co.2.2.2)

theorem countersFit (x : Body) : Samples (run x) where
  tail j h := (counters groups j h).2.symm
  head j lo h := by
    rw [(counters groups j h).1]
    change stop (j/2-2) = creditAt j
    unfold stop creditAt;omega

theorem edges (x : Body) : Edges (run x) where
  flush j _ _ := by simp [run,stamp]
  reserve j _ _ _ := by simp [run,stamp];omega
  see j _ := by simp [run,stamp];omega
  start j _ u := by have := range u; simp [run,stamp];omega
  finish j _ u := by have := range u; simp [run,stamp];omega
  cross j _ _ := by simp [run,stamp]

theorem existsRun (x : Body) :
    ∃ e, Consistent (p x) e ∧ Samples e ∧ Edges e :=
  ⟨run x,consistent x,countersFit x,edges x⟩

#assert_proof_axioms existsRun

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
