import DualData
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Frame
variable (b : Frame)
def time : Op → Nat
  | .put j _ => b.write j
  | u => 100*b.s.stamp b.seed u
end Frame

namespace Frame.Valid
variable {b : Frame} (h : b.Valid)
include h

theorem size {j} (hj : j < b.s.n) : j < 128 := by rwa [h.dims.1] at hj
theorem line {j} (hj : j < b.s.n) : b.line j := h.fits ⟨j,h.size hj⟩
theorem placed {j} (hj : j < b.s.n) :
    100*b.s.tx j ≤ b.write j ∧ b.write j < 10000*b.s.post (b.s.own j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h.line hj
  exact ⟨by assumption,by omega⟩

omit h in
theorem ordinary {u} (rd : b.s.access u = .read) :
    b.time u = 100*b.s.stamp b.seed u := by
  rcases b.s.reads rd with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩ <;> rfl

theorem delay {u} (wr : b.s.access u = .write) :
    100*b.s.stamp b.seed u ≤ b.time u := by
  rcases b.s.writes wr with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl⟩|⟨_,_,rfl,hj⟩
  all_goals first | exact Nat.le_refl _ | exact (h.placed hj).1

theorem pick : b.s.Picks b.seed := h.dense.seed

theorem monotone {i j} (lt : i < j) (hj : j < b.s.n) :
    b.write i < b.write j := by
  have := h.size hj
  induction j with
  | zero => omega
  | succ k ih =>
   suffices last : b.write k < b.write (k+1) by
     rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|e
     · exact last
     · exact Nat.lt_trans (ih e (by omega) (by omega)) last
   have hk := this
   have t := h.dims.1
   have x := h.line (j:=k) (by omega)
   have y := h.line (j:=k+1) (by omega)
   have := x.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk
   have := y.2.2.2.2.2.2.2.2.2.1
   unfold write at *
   omega

theorem sameClock {u v} (wu : b.s.access u = .write) (wv : b.s.access v = .write)
    (eq : u.cell = v.cell) (lt : b.s.stamp b.seed u < b.s.stamp b.seed v) :
    b.time u < b.time v := by
  have high := h.delay wv
  rcases b.s.writes wu with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl⟩|⟨i,c,rfl,hi⟩
  all_goals try exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (by decide : 0<100)) high
  rcases b.s.writes wv with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl⟩|⟨j,d,rfl,hj⟩
  · cases eq
  · cases eq
  · exact False.elim (Nat.not_lt_zero _ lt)
  change b.s.tx i < b.s.tx j at lt
  rcases Nat.lt_trichotomy i j with l|rfl|g
  · exact h.monotone l hj
  · exact False.elim (Nat.lt_irrefl _ lt)
  · exact False.elim (Nat.lt_asymm lt (h.dense.putMono h.pick g (Cell.slot.inj eq).1.symm hi))

theorem legal {u} (rd : b.s.access u = .read) :
    b.time (b.s.source b.seed u) < b.time u := by
  have lt := (h.dense.legal h.pick rd).2.2
  rcases b.s.reads rd with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨j,v,rfl,hj⟩
  all_goals try exact Nat.mul_lt_mul_of_pos_left lt (by decide : 0<100)
  have := h.placed hj
  have := h.dense.visible h.pick j hj
  have := h.dense.rxBounds j hj v
  change b.write j < 100*b.s.rx j v
  omega

#assert_proof_axioms legal
end Frame.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
