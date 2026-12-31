import SparseGraph
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map.Valid
variable {p : Map} (h : p.Valid)
include h

theorem injectDst {i j} (hi : i < 26) (hj : j < 26) (eq : p.dst i = p.dst j) : i=j :=
  ((h.line i hi).2.2.2.2.2.2.1).symm.trans
    ((congrArg p.back eq).trans (h.line j hj).2.2.2.2.2.2.1)

theorem laterHost (a : Fin 2) {i j} (lt : i < j) (eq : i%4=j%4) (hj : j < 64) :
    p.t.host a i+15 < p.t.host a j := by
  have := h.before a 0 (i:=i) (by omega)
  have := h.reuse a 0 lt eq hj
  omega

theorem newer (b : Bank) {i j} (a : p.enabled b i) (c : p.enabled b j)
    (eq : p.index b i = p.index b j) (lt : i < j) : p.tick b i < p.tick b j := by
  cases b <;> simp only [enabled,tick,index,Fused.cell,Fused.Plan.tick,Fused.Plan.enabled] at *
  · omega
  · have := h.laterHost 0 lt eq c;omega
  · rename_i s _;have := h.laterHost s lt eq c;omega
  · have := h.gap false lt c;omega
  · exact False.elim (Nat.ne_of_lt lt (h.injectDst a.1 c.1 eq))
  · have := h.gap true lt c;omega
  · exact False.elim (Nat.ne_of_lt lt (h.injectDst a c eq))
  · exact h.tailMono _ lt c
  · exact h.headMono _ lt c
  · exact (h.reportMono _ _ lt c.1).2 a.2
  all_goals first | contradiction | omega

theorem wire (a : Fin 2) (r : Peer) (c : Col) {i u} (hi : i < 64)
    (lo : (p.t.visit a r (i/2)).work < u) (high : u < (p.t.visit a r (i/2)).report) :
    p.window (.wire a c) i u := by
  have := h.before a r hi
  refine ⟨hi,show p.t.host a i + 13 < u by omega,?_⟩
  intro j lt hj eq
  have := h.reuse a r lt eq hj
  change u < p.t.host a j + 13
  omega

theorem inspect (a : Fin 2) (r : Peer) {i} (hi : i < 64) :
    let v := p.t.visit a r (i/2)
    v.work < p.inspectAt a r i ∧ p.inspectAt a r i < v.report := by
  have := h.before a r hi
  dsimp only [inspectAt]
  split
  · subst r
    have e : (p.t.visit a 0 (i/2)).work+1580 = (p.t.visit a 0 (i/2)).report :=
      (h.routes a ⟨i,hi⟩).2.2.2.2
    split <;> (try split) <;> omega
  · dsimp only [Fused.Plan.inspectTime]
    split <;> (try split) <;> omega

theorem hitAt (j : Nat) (hj : j < 26) :
    let v := p.t.visit (p.src j) 0 (p.q j/2)
    p.q j < 64 ∧ p.inspectAt (p.src j) 0 (p.q j) < p.beginAt false j + 100 ∧
    v.work < p.beginAt false j + 100 ∧ p.beginAt false j + 650 < v.report := by
  obtain ⟨hi,hit,_,_,_,_,_,_,_,eq,done,_⟩ := h.line j hj
  simp [inspectAt,hit,beginAt]
  omega

theorem effect {b i u l} (hit : p.Issued b i u l) : p.window b i u := by
  induction hit with
  | input a q c bound _ =>
    have s : p.side a (q/2) := h.sides a ⟨_,by omega⟩
    have lo := s.2.2.1
    exact ⟨bound,show 1 < p.t.host a q by unfold Fused.Plan.host;omega,
      fun _ lt _ eq => False.elim (Nat.ne_of_lt lt eq)⟩
  | stage q c bound =>
    refine ⟨bound,show p.t.host 0 q+3 < p.t.host 0 q+8 by omega,?_⟩
    intro j lt hj eq
    have := h.laterHost 0 lt eq hj
    change _ < p.t.host 0 j+3
    omega
  | inspect a r i m bound =>
    exact h.wire a r _ bound (h.inspect a r bound).1 (h.inspect a r bound).2
  | fetch j c bound =>
    obtain ⟨b,_,lo,hi⟩ := h.hitAt j bound
    exact h.wire _ 0 _ b lo (by omega)
  | take part j bound =>
    refine ⟨by cases part <;> exact bound,?_,?_⟩
    · cases part <;> simp [Part.shared,Part.rx,tick]
    intro k lt hk _
    have := h.gap part.rx lt (show k < 26 by cases part <;> exact hk)
    cases part <;> simp only [Part.shared,Part.rx,tick] at * <;> omega
  | metadata j m bound =>
    have lim : p.s.done j < 10000 := h.limit ⟨j,bound⟩
    refine ⟨⟨bound,m,rfl⟩,?_,fun _ lt hj eq => False.elim (Nat.ne_of_lt lt (h.injectDst bound hj.1 eq))⟩
    change p.beginAt true j + 505 < 100000002
    simp [beginAt];omega
  | final j k bound =>
    have lim : p.s.done j < 10000 := h.limit ⟨j,bound⟩
    refine ⟨bound,?_,fun _ lt hj eq => False.elim (Nat.ne_of_lt lt (h.injectDst bound hj eq))⟩
    change p.beginAt true j + finalAt k < 100000002
    cases k <;> simp [beginAt,finalAt] <;> omega
  | permit a i lo bound =>
    have grant := h.grant a lo bound
    refine ⟨show i/2-2 < 32 by omega,show p.t.head a (i/2-2) < p.t.host a i-5 by omega,?_⟩
    intro k gt hk _
    change p.t.host a i-5 < p.t.head a k
    rcases Nat.eq_or_lt_of_le (show i/2-1 ≤ k by omega) with e|l
    · rw [←e];omega
    have := h.headMono a l hk;omega
  | visible a r k bound =>
    obtain ⟨_,_,hi,early,next,_⟩ := h.cut a r bound
    refine ⟨hi,early,?_⟩
    intro j gt hj _
    change j < 32 at hj
    have lo := next (by omega)
    rcases Nat.eq_or_lt_of_le gt with e|l
    · rw [←e];exact lo
    exact Nat.lt_trans lo (h.tailMono a l hj)
  | report a r k bound nz =>
    obtain ⟨_,_,_,_,_,ctrl⟩ := h.scanFacts a r k bound
    obtain ⟨_,hi,real,before,_,next⟩ := ctrl nz
    exact ⟨⟨hi,real⟩,before,fun j lt hj _ => next j lt hj.1⟩
  | retired a r k bound zero =>
    have before := (h.scanFacts a r k bound).2.2.2.2.1 zero
    rw [h.lastEq a r k bound] at before
    exact ⟨rfl,before,fun j lt hj _ => False.elim (Nat.ne_of_lt lt hj.symm)⟩

#assert_proof_axioms effect
end Map.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
