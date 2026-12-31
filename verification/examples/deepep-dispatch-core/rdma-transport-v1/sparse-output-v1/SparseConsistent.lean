import SparseProgram
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map.Valid
variable {p : Map} (h : p.Valid)
include h
variable {f : Nat → Nat} (sel : p.s.Picks f)
include sel

omit h sel in
theorem unchanged {u} (w : p.s.access u = .write) :
    p.ringTime f u = 100*p.s.stamp f u := by
  rcases p.s.writes w with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl⟩|⟨_,_,rfl,_⟩ <;> rfl

theorem earlier {u} (rd : p.s.access u = .read) :
    p.ringTime f u ≤ 100*p.s.stamp f u := by
  rcases p.s.reads rd with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨i,v,rfl,hi⟩
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  cases v <;> try exact Nat.le_refl _
  have := h.shape.visible sel i hi
  rename_i lane col
  have := h.shape.rxBounds i hi (.header lane col)
  change 10000*p.s.watch f (p.s.seen i)+50 ≤ 100*p.s.rx i (.header lane col)
  omega

theorem inOrder {u} (rd : p.s.access u = .read) :
    p.ringTime f (p.s.source f u) < p.ringTime f u := by
  have orig := Nat.mul_lt_mul_of_pos_left (h.shape.legal sel rd).2.2 (by decide : 0 < 100)
  rcases p.s.reads rd with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨i,v,rfl,hi⟩
  · exact orig
  · exact orig
  cases v <;> try exact orig
  have := h.shape.visible sel i hi
  have := h.shape.txBounds i hi
  change 100*p.s.tx i < 10000*p.s.watch f (p.s.seen i)+50
  omega

theorem po {u v} (edge : p.PO u v) : p.time f u < p.time f v := by
  cases edge with
  | control po =>
    have lt := Nat.mul_lt_mul_of_pos_left (h.shape.localOrder sel po) (by decide : 0 < 100)
    cases po <;> exact lt
  | reuse side i j g pick lt hj =>
    cases side
    · change p.beginAt false i+650 < p.beginAt false j+20
      have := h.gap false lt hj;omega
    have a := h.shape.place i (h.sizeAt (Nat.lt_trans lt hj))
    have b := h.shape.place j (h.sizeAt hj)
    have inc : p.s.seen i < p.s.seen j := by
      have si : p.s.seen i = i+1 := (h.line _ (Nat.lt_trans lt hj)).2.2.2.2.2.2.2.1
      omega
    have := h.shape.priorCut pick a.2.2.2.2.2.1 b.2.2.2.2.2.1 inc
    change 100*(100*p.s.done i+62)+650 < 10000*p.s.watch g (p.s.seen j)+51
    omega
  | submit j hj =>
    have b := h.shape.place _ (h.sizeAt hj)
    have := h.shape.bounds _ b.1
    change 10000*p.s.reserve (p.s.own j)+440+650 < 100*(100*p.s.post (p.s.own j))
    omega
  | refund j hj =>
    have eq := (h.shape.place _ (h.sizeAt hj)).2.2.2.2.2.2
    change 100*(100*p.s.done j+62)+700 < 100*(100*p.s.ack (p.s.seen j)+90)
    omega
  | publish a i j lt hj => exact h.tailMono a lt hj
  | _ => simp [time,stamp,Map.step,consume]

theorem legal {u} (rd : p.kind u = .read) :
    p.kind (p.rf f u) = .write ∧ p.addr (p.rf f u) = p.addr u ∧
    p.time f (p.rf f u) < p.time f u := by
  cases u with
  | nvl u =>
    obtain ⟨w,e,_⟩ := h.shape.legal sel (u:=u) rd
    exact ⟨w,congrArg Sum.inl e,h.inOrder sel rd⟩
  | aux u =>
    obtain ⟨b,i,t,a,rfl,issue⟩ := p.read (e:=u) rd
    have ok := h.effect issue
    exact ⟨p.write ok.1,rfl,ok.2.1⟩

theorem inject {u v} (a : p.kind u = .write) (b : p.kind v = .write)
    (eq : p.addr u = p.addr v) (same : p.time f u = p.time f v) : u=v := by
  cases u <;> cases v <;> simp only [addr,kind,time,Sum.inl.injEq,Sum.inr.injEq] at * <;>
    try contradiction
  · rw [unchanged a,unchanged b] at same
    exact congrArg _ (h.shape.distinct sel a b eq (by omega))
  obtain ⟨g,i,rfl,hi⟩ := p.written a
  obtain ⟨w,j,rfl,hj⟩ := p.written b
  obtain ⟨rfl,cell⟩ := Prod.mk.inj eq
  rcases Nat.lt_trichotomy i j with lt|rfl|gt
  · exact False.elim (Nat.ne_of_lt (h.newer g hi hj cell lt) same)
  · rfl
  exact False.elim (Nat.ne_of_lt (h.newer g hj hi cell.symm gt) same.symm)

theorem later {u v} (a : p.kind u = .read) (b : p.kind v = .write)
    (eq : p.addr (p.rf f u) = p.addr v) (lt : p.time f (p.rf f u) < p.time f v) :
    p.time f u < p.time f v := by
  cases u <;> cases v <;> simp only [rf,addr,kind,time,Sum.inl.injEq,Sum.inr.injEq] at * <;>
    try contradiction
  · rw [unchanged (h.shape.legal sel a).1,unchanged b] at lt
    rw [unchanged b]
    exact Nat.lt_of_le_of_lt (h.earlier sel a)
      (Nat.mul_lt_mul_of_pos_left (h.shape.future sel a b eq (by omega)) (by decide))
  obtain ⟨g,i,t,l,rfl,issue⟩ := p.read a
  obtain ⟨w,j,rfl,hj⟩ := p.written b
  obtain ⟨rfl,cell⟩ := Prod.mk.inj eq
  obtain ⟨hi,_,next⟩ := h.effect issue
  rcases Nat.lt_trichotomy i j with l|rfl|gt
  · exact next _ l hj cell
  · exact False.elim (Nat.lt_irrefl _ lt)
  exact False.elim (Nat.lt_asymm lt (h.newer g hj hi cell.symm gt))

theorem consistent (old : Body) : Consistent (p.program old) (p.run old f) where
  rfIsWrite rd := (h.legal sel rd).1
  rfSameAddress rd := (h.legal sel rd).2.1
  valueAgreement _ := rfl
  programOrderCausal edge := h.po sel edge
  directSyncCausal rd _ _ _ := (h.legal sel rd).2.2
  causeTrans := Nat.lt_trans
  causeIrrefl _ := Nat.lt_irrefl _
  coherenceTyped c := ⟨c.1,c.2.1,c.2.2.1⟩
  coherenceTrans a b := ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,Nat.lt_trans a.2.2.2 b.2.2.2⟩
  coherenceIrrefl _ c := Nat.lt_irrefl _ c.2.2.2
  coherenceTotal := by
    intro u v a b eq ne
    rcases Nat.lt_trichotomy (p.time f u) (p.time f v) with lt|same|lt
    · exact .inl ⟨a,b,eq,lt⟩
    · exact False.elim (ne (h.inject sel a b eq same))
    · exact .inr ⟨b,a,eq.symm,lt⟩
  causalWritesCoherent a b eq c := ⟨a,b,eq,c⟩
  initializationCoherent := by
    intro u v a b eq init other
    cases u with
    | aux u => cases init
    | nvl u =>
      cases v with
      | aux => cases eq
      | nvl v =>
        have c := (h.shape.consistent sel p.s.payload old).initializationCoherent
          (a:=u) (b:=v) a b (Sum.inl.inj eq) (by cases u <;> exact init) (by cases v <;> exact other)
        refine ⟨a,b,eq,?_⟩
        change p.ringTime f u < p.ringTime f v
        rw [unchanged (show p.s.access u = .write from a),unchanged (show p.s.access v = .write from b)]
        exact Nat.mul_lt_mul_of_pos_left c.2.2.2 (by decide)
  noCommunicationCycle := by
    intro u v ab comm
    cases comm with
    | readsFrom rd => exact Nat.lt_asymm ab (h.legal sel rd).2.2
    | fromRead rd co => exact Nat.lt_asymm ab (h.later sel rd co.2.1 co.2.2.1 co.2.2.2)

#assert_proof_axioms consistent
end Map.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
