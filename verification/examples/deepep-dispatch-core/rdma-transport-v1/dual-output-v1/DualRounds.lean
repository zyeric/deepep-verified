import DualReader
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Frame
variable (b : Frame)
def sorted := ∀ s, ∀ k : Fin 32, ∀ r : Peer, r.val+1 < 8 →
  (b.p.t.visit s r k).scan < (b.p.t.visit s ⟨(r.val+1)%8,by omega⟩ k).scan

def Rounds (X : Execution Node Nat) := ∀ s r k, k < 32 →
  let q := Node.base (.aux (b.p.t.scanAt s r k))
  (0 < k → X.cause (.base (.aux (.write (.back s) (k-1)))) q) ∧
  (r.val+1 < 8 → X.cause q
    (.base (.aux (b.p.t.scanAt s ⟨(r.val+1)%8,by omega⟩ k)))) ∧
  X.cause q (.base (.aux (.write (.back s) k)))
end Frame

namespace Cut.Valid
variable {b : Frame} {g : Cut b} (v : g.Valid) (h : b.Valid)
variable {f : Nat → Nat} (sel : b.p.s.Picks f)
include v h sel

omit h v sel in
theorem tick (s r k) :
    b.stamp f (.base (.aux (b.p.t.scanAt s r k))) = (b.p.t.visit s r k).scan := by
  unfold Fused.Plan.scanAt
  dsimp only;split <;> rfl

omit sel in
theorem rounds (x y : Body) (sorted : b.sorted) : b.Rounds (g.run x y f) := by
  intro s r k hk
  have above := (h.sparse.scanFacts s r k hk).2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,before,_⟩ := h.sparse.cut s r hk
  refine ⟨?_,?_,?_⟩
  · intro lo
    refine keep ?_ ?_
    · rw [tick];exact before lo
    intro trigger _
    change g.hotAux (b.p.t.scanAt s r k) = true ∨ _
    rw [v.scan hk]
    exact .inl (Bool.or_eq_true_iff.mpr (.inr (decide_eq_true ⟨⟨k-1,by omega⟩,before lo,trigger⟩)))
  · intro lo
    have inc := sorted s ⟨k,hk⟩ r lo
    refine keep ?_ ?_
    · rw [tick,tick];exact inc
    intro trigger _
    change g.hotAux (b.p.t.scanAt s r k) = true at trigger
    rw [v.scan hk] at trigger
    have diff : (r == 7) = false := by
      have : r ≠ 7 := by intro E; subst r; exact (by decide : ¬((7 : Peer).val + 1 < 8)) lo
      simp [this]
    rw [diff] at trigger
    obtain ⟨i,t,a⟩ := of_decide_eq_true (show g.afterHead s (b.p.t.visit s r k).scan = true from trigger)
    apply Or.inl
    change g.hotAux (b.p.t.scanAt s _ k) = true
    rw [v.scan hk]
    exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true ⟨i,Nat.lt_trans t inc,a⟩))
  · refine keep ?_ ?_
    · rw [tick];exact above
    exact fun yes _ => .inl (v.active h hk yes)

#assert_proof_axioms rounds
end Cut.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
