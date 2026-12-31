import PulseFacts
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Shape
variable (s : Shape)
-- Observation indices are positive exclusive consumer ends, not
-- post ordinals. All tickets in an acquired chunk share that event.
def watch (f : Nat → Nat) (a : Nat) := s.point (f a)
def tx (j : Nat) := 100*s.reserve (s.own j) + (j - s.start (s.own j)) + 10
def rx (j : Nat) (v : Use) := 100*s.done j + 20*(j+4-s.seen j) + 1 + Four.lag v

end Shape

namespace Shape.Valid
variable {s : Shape} (h : s.Valid)
include h

theorem ownerBefore {j k} (hj : j < s.n) (hk : k < s.m) (gt : j < s.upper k) :
    s.post (s.own j) ≤ s.post k := by
  rcases Nat.eq_or_lt_of_le (h.locate hj hk gt) with e|lt
  · rw [e];omega
  have := h.next lt hk
  have := h.bounds k hk
  omega

theorem watchAt {f} (sel : s.Picks f) {a} (pa : s.paid a) :
    s.post (f a) < s.watch f a ∧ s.watch f a < s.ack a ∧
    ∀ k, f a < k → k < s.m → s.watch f a < s.post k := by
  obtain ⟨lo,succ,hi,_⟩ := h.cuts pa (sel a pa)
  refine ⟨lo,hi,?_⟩
  intro k lt hk
  unfold watch
  have before := succ (by omega)
  rcases Nat.eq_or_lt_of_le (show f a + 1 ≤ k by omega) with e|less
  · rwa [e] at before
  have := h.next less hk
  have := h.bounds k hk
  omega

theorem visible {f} (sel : s.Picks f) (j : Nat) (hj : j < s.n) :
    s.post (s.own j) < s.watch f (s.seen j) ∧ s.watch f (s.seen j) < s.done j := by
  obtain ⟨_,_,_,gt,_,paid,done⟩ := h.place j hj
  obtain ⟨hk,eq,_⟩ := sel _ paid
  obtain ⟨lo,hi,_⟩ := h.watchAt sel paid
  exact ⟨Nat.lt_of_le_of_lt (h.ownerBefore hj hk (by omega)) lo,done.symm ▸ hi⟩

-- A consumer cannot observe the next value before paying this one.
theorem priorCut {f} (sel : s.Picks f) {a b} (pa : s.paid a) (pb : s.paid b)
    (lt : a < b) : s.ack a < s.watch f b := by
  have gap : ∃ j, j < s.n ∧ s.seen j = b ∧ s.seen (j-1) < b ∧ a ≤ j := by
    obtain ⟨pos,bound,eq⟩ := pb
    suffices ∀ k, k < s.n → s.seen k = b → a ≤ k →
        ∃ j, j < s.n ∧ s.seen j = b ∧ s.seen (j-1) < b ∧ a ≤ j from
      this (b-1) (by omega) eq (by omega)
    intro k
    induction k with
    | zero => intro _ _ bad;have := pa.1;omega
    | succ k ih =>
      intro hk eq low
      obtain ⟨le,_,_⟩ := h.order (i:=k) (by omega) hk
      rcases Nat.eq_or_lt_of_le le with e|ne
      · have a_lt : a ≤ k := by
          by_cases c : a = k+1
          · have bad := pa.2.2
            rw [c,Nat.add_sub_cancel,e,eq] at bad
            omega
          omega
        exact ih (by omega) (e.trans eq) a_lt
      · exact ⟨k+1,hk,eq,by rw [Nat.add_sub_cancel];omega,low⟩
  obtain ⟨j,hj,eq,before,le⟩ := gap
  have pos := pa.1
  obtain ⟨_,_,_,_,_,_,_,_,edge,_,_,start,_⟩ := h.hit j hj
  have gt : s.seen (j-1) < s.seen j := by omega
  have prev := ((edge (by omega)).2 gt).1
  have same := start (by omega) gt
  rw [eq] at same
  have point := (h.cuts pb (sel _ pb)).2.2.2
  rw [same] at point
  have ready := point (by omega)
  have old : s.paid j := ⟨by omega,by omega,prev⟩
  rcases Nat.eq_or_lt_of_le le with rfl|less
  · exact ready
  exact Nat.lt_trans (h.heads pa old less) ready

theorem headWindow {k} (hk : k < s.m) (fresh : s.needHead k)
    {a} (pa : s.paid a) (lt : s.grant k < a) :
    s.reserve k < s.ack a := by
  obtain ⟨_,_,small,_,next⟩ := h.fresh hk fresh
  have le := (h.preceding lt pa).1
  rcases Nat.eq_or_lt_of_le le with e|less
  · rwa [e] at next
  exact Nat.lt_trans next (h.heads (h.place _ small).2.2.2.2.2.1 pa less)

theorem txBounds (j : Nat) (hj : j < s.n) :
    100*s.reserve (s.own j) < s.tx j ∧ s.tx j < 100*s.post (s.own j) := by
  have ticket := h.place j hj
  have := h.bounds _ ticket.1
  unfold tx;omega

theorem rxBounds (j : Nat) (hj : j < s.n) (v : Use) :
    100*s.done j < s.rx j v ∧ s.rx j v < 100*s.done j + 90 := by
  have := h.place j hj
  have := Four.bounds v
  unfold rx;omega

theorem laterPut {i j} (lt : i < j) (same : i%4 = j%4) (hj : j < s.n) (v : Use) :
    s.rx i v < s.tx j := by
  obtain ⟨_,_,_,paid,_,ack,held,room⟩ := h.credit j (by omega) hj
  have done := (h.preceding (j:=i) (by omega) paid).2
  have := h.rxBounds i (by omega) v
  have := h.txBounds j hj
  omega

#assert_proof_axioms priorCut
#assert_proof_axioms laterPut
end Shape.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
