import FusionProgram
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Plan.Valid
variable {t : Plan} {d : LedgerData} {rs : List Row} (h : t.Valid d rs)
include h

theorem beforeRefund {j k : Nat} (lt : j/2 ≤ k) (bound : k < 64) (fixed : t.paid k) :
    t.seen j ≤ t.r j ∧ t.r j+85 < t.ack k := by
  obtain ⟨_,hi,_,eq,_,_,_,_,release,_,_,before⟩ := h.control j (by omega)
  have le : t.ends (j/2) ≤ k := by
    rcases Nat.eq_or_lt_of_le lt with a|a
    · rw [a,show t.ends k = k from fixed];exact Nat.le_refl _
    omega
  rcases Nat.eq_or_lt_of_le le with same|later
  · rw [same] at release;omega
  have := h.receipts later bound eq
  omega

theorem localOrder {u v} (link : Local t u v) : t.stamp u < t.stamp v := by
  induction link with
  | again i j lt hj =>
    have := (h.advances lt hj).1
    change t.f i+40 < t.f j+8;omega
  | exportTail j hj =>
    have a := (h.control j hj).2.2.2.2.2.2.2.2.2.2.1
    change t.f j+85 < t.signal (j/2);omega
  | credit j lo hj =>
    have := h.control j hj
    have := h.grantAt j lo hj
    change t.permit j < t.f j+43;omega
  | proxy j hj =>
    have := h.control j hj
    change t.seen j < t.r j+5;omega
  | gate j hj =>
    have := h.control j hj
    change t.seen j < t.r j+1;omega
  | first j v _ =>
    change t.r j+1 < t.r j+lag v
    cases v <;> simp [lag]
  | last j v _ =>
    change t.r j+lag v < t.r j+85
    cases v <;> simp [lag]
  | reuse rx i j lt hj =>
    have a := h.advances lt hj
    cases rx <;> simp only [stepAt,stamp,beginAt] <;> simp <;> omega
  | publish j hj =>
    have a := (h.control j hj).2.2.2.2.2.2.2.2.2.2.1
    change t.f j+80 < t.signal (j/2);omega
  | sender s _ _ lt hj => exact h.tailMono s lt hj
  | ordered i j lt hj => exact h.signals lt hj
  | reserve j lo hj =>
    have a := h.control j hj
    have b := h.grantAt j lo hj
    change t.permit j < t.f j+45;omega
  | release j k lt small fixed => exact (h.beforeRefund lt small fixed).2
  | submit j k lt small fixed =>
    have a := h.beforeRefund lt small fixed
    change t.seen j < t.ack k;omega
  | admit j lo hj =>
    have a := h.control j hj
    have b := h.grantAt j lo hj
    change t.permit j < t.signal (j/2);omega
  | submitted j _ => change t.r j+50 < t.r j+55;omega
  | field j k _ => change t.r j+62 < t.r j+66;omega
  | user => exact (by decide : 2000001 < 2000002)
  | _ => simp [stamp,stepAt]

theorem legal {u} (rd : t.access u = .read) :
    t.access (rf u) = .write ∧ loc (rf u) = loc u ∧ t.stamp (rf u) < t.stamp u := by
  obtain ⟨_,_,_,_,rfl,hit⟩ := t.read rd
  exact ⟨t.write (h.effect hit).1,rfl,(h.effect hit).2.1⟩

theorem inject {u v} (wu : t.access u = .write) (wv : t.access v = .write)
    (eq : loc u = loc v) (tm : t.stamp u = t.stamp v) : u = v := by
  rcases t.written wu with ⟨s,c,rfl,_⟩|⟨b,i,rfl,a⟩ <;>
    rcases t.written wv with ⟨r,l,rfl,_⟩|⟨d,j,rfl,z⟩
  · simp [loc] at eq;rw [eq.1,eq.2]
  · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
    change 0 = t.f j+70 at tm;omega
  · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
    change t.f i+70 = 0 at tm;omega
  · obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    rcases Nat.lt_trichotomy i j with lt|same|gt
    · exact False.elim ((Nat.ne_of_lt (h.newer b a z e lt)) tm)
    · rw [same]
    · exact False.elim ((Nat.ne_of_lt (h.newer b z a e.symm gt)) tm.symm)

theorem later {u v} (rd : t.access u = .read) (wr : t.access v = .write)
    (eq : loc (rf u) = loc v) (lt : t.stamp (rf u) < t.stamp v) :
    t.stamp u < t.stamp v := by
  obtain ⟨b,i,s,l,rfl,hit⟩ := t.read rd
  rcases t.written wr with ⟨_,_,rfl,_⟩|⟨_,j,rfl,bound⟩
  · exact False.elim (Nat.not_lt_zero _ lt)
  obtain ⟨rfl,e⟩ := Prod.mk.inj eq
  obtain ⟨ok,_,next⟩ := h.effect hit
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact next j a bound e
  · subst j;exact False.elim (Nat.lt_irrefl _ lt)
  · exact False.elim (Nat.lt_asymm lt (h.newer _ bound ok e.symm a))

theorem consistent (slots : List Nat) : Consistent (t.program slots) (t.run slots) where
  rfIsWrite rd := (h.legal rd).1
  rfSameAddress rd := (h.legal rd).2.1
  valueAgreement _ := rfl
  programOrderCausal x := h.localOrder x
  directSyncCausal rd _ _ _ := (h.legal rd).2.2
  causeTrans := Nat.lt_trans
  causeIrrefl _ := Nat.lt_irrefl _
  coherenceTyped c := ⟨c.1,c.2.1,c.2.2.1⟩
  coherenceTrans a b := ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,Nat.lt_trans a.2.2.2 b.2.2.2⟩
  coherenceIrrefl _ c := Nat.lt_irrefl _ c.2.2.2
  coherenceTotal := by
    intro u v a b eq ne
    rcases Nat.lt_trichotomy (t.stamp u) (t.stamp v) with lt|same|lt
    · exact .inl ⟨a,b,eq,lt⟩
    · exact False.elim (ne (h.inject a b eq same))
    · exact .inr ⟨b,a,eq.symm,lt⟩
  causalWritesCoherent a b eq c := ⟨a,b,eq,c⟩
  initializationCoherent := by
    intro u v w wr eq init other
    refine ⟨w,wr,eq,?_⟩
    rcases t.written w with ⟨s,c,rfl,_⟩|⟨_,_,rfl,_⟩
    · rcases t.written wr with ⟨_,_,rfl,_⟩|⟨b,j,rfl,_⟩
      · exact False.elim (other trivial)
      obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      change 0 < t.f j+70;omega
    · contradiction
  noCommunicationCycle := by
    intro u v ab comm
    cases comm with
    | readsFrom rd => exact Nat.lt_asymm ab (h.legal rd).2.2
    | fromRead rd co => exact Nat.lt_asymm ab (h.later rd co.2.1 co.2.2.1 co.2.2.2)

#assert_proof_axioms consistent
end Plan.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
