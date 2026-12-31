import DualRounds
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Frame
variable (b : Frame)

def Transport (x y : Body) (X : Execution Node Nat) (j : Fin 128) (c : Col) :=
  let a := b.src j
  let i := b.q j
  let wire := Node.base (b.wire j c)
  let source := Node.pull j c
  let put := Node.dense (.put j c)
  let report := Node.base (b.p.returned a 7 i)
  let P := b.program x y
  P.access source = .read ∧ Exact P X source wire ∧
  X.cause wire source ∧ X.cause (.base (b.p.flag a 7 i 1)) source ∧
  X.cause source (.base (b.m.dense j)) ∧ X.cause (.base (b.m.dense j)) put ∧
  P.writeValue put = X.readValue source ∧
  X.cause put report ∧ X.cause report (.dense (.post (b.s.own j))) ∧
  (j.val+1 < 128 → X.cause put (.base (b.p.flag (b.src (j.val+1)) 7 (b.q (j.val+1)) 1))) ∧
  ∀ i', i < i' → i%4=i'%4 → i' < 64 → ∀ d,
    X.cause source (.base (.aux (.write (.wire a d) i')))

def Current (X : Execution Node Nat) (j : Fin 128) (v : Use) :=
  let u := Node.dense (.load j v)
  X.readsFrom u = .dense (.put j v.col) ∧
  X.readValue u = X.readValue (.pull j v.col) ∧
  X.cause (.pull j v.col) u ∧
  X.cause u (.dense (.pay (b.s.seen j))) ∧
  ∀ k, j.val < k → j.val%4=k%4 → k < 128 →
    let a := (b.s.row k).head
    let r := Node.dense (.poll (b.s.origin (b.s.own k)))
    X.readsFrom r = .dense (.pay a) ∧ X.cause u (.dense (.pay a)) ∧
    X.cause (.dense (.pay a)) r ∧
    ∀ c, X.cause r (.dense (.put k c)) ∧ X.cause u (.dense (.put k c))

structure Joint (x y : Body) (X : Execution Node Nat) : Prop where
  ok : Consistent (b.program x y) X
  sparse : b.p.Complete x (left X)
  dense : b.s.FitsRun b.s.payload y (right X)
  rounds : b.Rounds X
  arrived : b.s.Received (right X)
  transfer : ∀ j c, b.Transport x y X j c
  current : ∀ j v, b.Current X j v

end Frame

namespace Frame.Valid
variable {b : Frame} (h : b.Valid)
include h

theorem payload (j : Fin 128) (c : Col) :
    b.s.payload j c = b.p.valueAt (b.src j) (b.q j) c := by
  obtain ⟨lo,_,token,_,mask,fields,_⟩ := h.line (h.bound j)
  have hi : (b.s.row j).token/128 = (b.src j).val := by omega
  have rem : (b.s.row j).token%128 = 64+b.q j := by omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sent,_⟩ := h.dense.hit j (h.bound j)
  simp only [Shape.payload,Map.valueAt,sent,hi,rem,fields,mask]

end Frame.Valid
namespace Cut.Valid
variable {b : Frame} {g : Cut b} (v : g.Valid) (h : b.Valid)
variable {f : Nat → Nat} (sel : b.p.s.Picks f)
include v h sel

variable (x y : Body)
omit sel in
theorem transport (j : Fin 128) (c : Col) :
    b.Transport x y (g.run x y f) j c := by
  obtain ⟨lo,_,mark,after,post⟩ := h.times j
  have rel := (h.sparse.report x f (b.src j) 7 lo).2
  refine ⟨rfl,⟨rfl,rfl⟩,into (h.guard j c).2.1,into (Nat.lt_add_of_pos_right (by decide : 0<2)),
    into mark ?_,into (Nat.lt_add_of_pos_right (by decide : 0<5)),h.payload j c,
    into ?_,into ?_,?_,?_⟩
  · change decide (2000 ≤ 2000+j.val ∧ 2000+j.val < 2128) = true
    simp;omega
  · change b.write j < b.p.time f (b.p.returned (b.src j) 7 (b.q j))
    rw [rel];omega
  · change b.p.time f (b.p.returned (b.src j) 7 (b.q j)) < 100*(100*b.s.post (b.s.own j))
    rw [rel];omega
  · intro hj
    have rel := (h.line (h.bound j)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hj
    exact into (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0<5)) rel)
  · intro i' lt eq hi d
    have bound := (h.guard j d).2.2 i' lt hi eq
    refine keep bound ?_
    intro _ low
    change g.low < b.pullAt j at low
    have prev : g.low < (b.p.t.visit (b.src j) 7 (b.q j/2)).report := by
      unfold Frame.write at after;omega
    have later : g.low < (b.p.t.visit (b.src j) 7 (i'/2-2)).report := by
      rcases Nat.eq_or_lt_of_le (show b.q j/2 ≤ i'/2-2 by omega) with same|diff
      · rw [←same];exact prev
      exact Nat.lt_of_lt_of_le prev (h.sparse.reportMono _ 7 diff (by omega)).1
    have high := v.admit (b.src j) ⟨i',hi⟩ (show 4 ≤ i' by omega) later
    change g.high < b.p.t.host (b.src j) i' - 5 at high
    exact .inr (show g.high < b.p.t.host (b.src j) i' + 13 by omega)
end Cut.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual
