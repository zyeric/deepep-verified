import DualCut
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Cut.Valid
variable {b : Frame} {g : Cut b} (v : g.Valid) (h : b.Valid)
variable {f : Nat → Nat} (sel : b.p.s.Picks f)
include v h sel

open Map
variable (x y : Body)
omit h sel in
theorem scan {s r k} (hk : k < 32) :
    g.hotAux (b.p.t.scanAt s r k) = ((r == 7 && g.afterReport s k) || g.afterHead s (b.p.t.visit s r k).scan) := by
  by_cases eq : r = 7
  · subst r
    have q : (b.p.t.visit s 7 k).sampled = k+1 := v.back s ⟨k,hk⟩
    simp [Fused.Plan.scanAt,q,hotAux]
  · simp only [Fused.Plan.scanAt]
    have same : (⟨s.val%2,by omega⟩ : Fin 2) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
    split <;> simp [hotAux,same,show (r == 7) = false by simp [eq]]

omit sel in
theorem active {s r k} (hk : k < 32) (hot : g.hotAux (b.p.t.scanAt s r k) = true) :
    g.afterReport s k = true := by
  rw [v.scan hk] at hot
  rcases Bool.or_eq_true_iff.mp hot with cond|prev
  · exact (Bool.and_eq_true_iff.mp cond).2
  obtain ⟨i,earlier,flag⟩ := of_decide_eq_true prev
  have high := (h.sparse.scanFacts s r k hk).2.2.1
  have lt : i.val < k := by
    rcases Nat.lt_trichotomy i.val k with small|same|big
    · exact small
    · rw [same] at earlier;omega
    have := h.sparse.headMono s big i.isLt;omega
  exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true flag)
    (h.sparse.reportMono s 7 lt hk).1)

omit sel in
theorem reader (a r i) (hi : i < 64) :
    b.p.Issuance (b.p.program x) (Frame.left (g.run x y f)) a r i := by
  obtain ⟨one,two,three,four,five,six,seven,eight,nine,rest⟩ := h.sparse.issuance x f a r i hi
  have k : i/2 < 32 := by omega
  refine ⟨one,two,three,four,five,six,?_,?_,?_,?_⟩
  · split at seven <;> rename_i test
    · rw [ite_eq_left test]
      refine ⟨seven.1,keep seven.2 ?_⟩
      intro hot _
      have : r = 7 := eq_of_beq hot
      subst r
      exact .inr v.exit
    · rw [ite_eq_right test];exact seven
  · refine keep eight ?_
    intro yes low
    have : r = 7 := eq_of_beq yes
    subst r
    have eq := (h.sparse.report x f a 7 hi).2
    change g.low < b.p.time f (b.p.returned a 7 i) at low
    rw [eq] at low
    change g.hotAux (b.p.t.scanAt a 7 (i/2)) = true ∨ _
    exact .inl (by rw [v.scan k];simp [afterReport,low])
  · refine keep nine ?_
    intro yes _
    change g.hotAux (b.p.t.scanAt a r (i/2)) = true at yes
    exact .inl (v.active h k yes)
  · intro m
    obtain ⟨e,t,u,w,z,d⟩ := rest m
    refine ⟨e,t,u,cold w,keep z (fun hot _ => .inl hot),keep d ?_⟩
    intro hot _
    have eq : r.val = 7 := eq_of_beq hot
    have : r = 7 := Fin.ext eq
    subst r
    exact .inl rfl

omit sel in
theorem credit (a r i j) (lt : i < j) (eq : i%4=j%4) (hj : j < 64) :
    b.p.Funded (b.p.program x) (Frame.left (g.run x y f)) a r i j ∧
      b.p.BeforeReuse (Frame.left (g.run x y f)) a r i j := by
  have z : 4 ≤ j := by omega
  have hi : i < 64 := by omega
  obtain ⟨⟨rd,ex,w,t,scanHead,ask,last⟩,later⟩ := And.intro (h.sparse.funded x f a r lt eq hj) (h.sparse.protectedWire (f:=f) x a r lt eq hj)
  refine ⟨⟨rd,ex,w,t,?_,?_,?_⟩,?_⟩
  · refine keep scanHead ?_
    intro hot _
    change g.hotAux (b.p.t.scanAt a r (i/2)) = true at hot
    have e := of_decide_eq_true (v.active h (by omega) hot)
    have q : i/2 ≤ j/2-2 := by omega
    have ord := Nat.eq_or_lt_of_le q
    have bound : (b.p.t.visit a 7 (i/2)).report ≤ (b.p.t.visit a 7 (j/2-2)).report := by
      rcases ord with same|less
      · rw [same];exact Nat.le_refl _
      exact (h.sparse.reportMono a 7 less (by omega)).1
    exact .inl (decide_eq_true (Nat.lt_of_lt_of_le e bound))
  · refine keep ask ?_
    intro hot _
    exact .inr (v.admit a ⟨j,hj⟩ z (of_decide_eq_true hot))
  · intro c;exact ⟨cold (last c).1,cold (last c).2⟩
  · intro c
    refine ⟨?_,fun u hu src id col => cold ((later c).2 u hu src id col)⟩
    intro m
    refine keep ((later c).1 m) ?_
    intro hot low
    have : r = 7 := Fin.ext (eq_of_beq hot : r.val = 7)
    subst r
    have t := (h.sparse.inspect a 7 hi).2
    have next := (h.sparse.reportMono a 7 (i:=i/2) (j:=j/2-2))
    change g.low < b.p.inspectAt a 7 i at low
    have prev : g.low < (b.p.t.visit a 7 (j/2-2)).report := by
      rcases Nat.eq_or_lt_of_le (show i/2 ≤ j/2-2 by omega) with same|diff
      · rw [←same];omega
      have := (next diff (by omega)).1;omega
    have bound := v.admit a ⟨j,hj⟩ z prev
    change g.high < b.p.t.host a j - 5 at bound
    exact .inr (show g.high < b.p.t.host a j + 13 by omega)

end Cut.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
