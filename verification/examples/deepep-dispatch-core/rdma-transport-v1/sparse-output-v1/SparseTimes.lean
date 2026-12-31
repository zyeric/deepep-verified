import SparseData
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Map
variable (p : Map)
def beginAt (side : Bool) (j : Nat) :=
  if side then 100*(100*p.s.done j+62) else 10000*p.s.reserve (p.s.own j)+440
end Map

namespace Map.Valid
variable {p : Map} (h : p.Valid)
include h

theorem line (j : Nat) (hj : j < 26) : p.line j := h.joined ⟨j,hj⟩
theorem sizeAt {j : Nat} (hj : j < 26) : j < p.s.n := h.size.symm ▸ hj

theorem order {i j : Nat} (lt : i < j) (hj : j < 26) :
    p.s.reserve (p.s.own i) < p.s.reserve (p.s.own j) ∧ p.s.done i < p.s.done j := by
  have hi := h.sizeAt (Nat.lt_trans lt hj)
  have b := h.sizeAt hj
  have a := h.shape.place _ hi
  have c := h.shape.place _ b
  have s : p.s.start (p.s.own j) = j := (h.line j hj).2.2.2.2.2.2.2.2.1
  have u := h.shape.locate hi c.1 (Nat.lt_trans lt c.2.2.1)
  have neq : p.s.own i ≠ p.s.own j := by intro eq;rw [←eq] at s;omega
  have := h.shape.next (Nat.lt_of_le_of_ne u neq) c.1
  have := h.shape.bounds _ a.1
  have si : p.s.seen i = i+1 := (h.line _ (Nat.lt_trans lt hj)).2.2.2.2.2.2.2.1
  exact ⟨by omega,(h.shape.order (Nat.le_of_lt lt) b).2.2 (by omega)⟩

theorem gap (side : Bool) {i j} (lt : i < j) (hj : j < 26) :
    p.beginAt side i + 1000 < p.beginAt side j := by
  have := h.order lt hj
  unfold beginAt;split <;> omega

theorem tx (j : Nat) (hj : j < 26) : 100*p.s.tx j = p.beginAt false j + 560 := by
  have s : p.s.start (p.s.own j) = j := (h.line j hj).2.2.2.2.2.2.2.2.1
  simp [Shape.tx,beginAt,s];omega

theorem rx (j : Nat) (hj : j < 26) (v : Use) :
    100*p.s.rx j v = p.beginAt true j + (100*Four.lag v - 100) := by
  have s : p.s.seen j = j+1 := (h.line j hj).2.2.2.2.2.2.2.1
  simp [Shape.rx,beginAt,s]
  cases v <;> simp only [Four.lag] <;> omega

theorem cut (a : Fin 2) (r : Peer) {k} (hk : k < 32) :
    p.t.boundary p.d a r k := h.visits a r ⟨k,hk⟩

omit h in
theorem ascend {f : Nat → Nat} {i j : Nat} (lt : i < j) (hj : j < 32)
    (step : ∀ k, k+1 < 32 → f k < f (k+1)) : f i < f j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|earlier
    · exact step _ hj
    exact Nat.lt_trans (ih earlier (by omega)) (step _ hj)

theorem tailMono (a : Fin 2) {i j} (lt : i < j) (hj : j < 32) :
    p.t.tail a i < p.t.tail a j := by
  apply ascend lt hj
  intro k hk
  have u : p.t.tail a k + 50 < (p.t.wire a (k+1)).pack :=
    ((h.sides a ⟨k,by omega⟩).2.2.2.1 hk).1
  unfold Fused.Plan.tail at *;omega

theorem headMono (a : Fin 2) {i j} (lt : i < j) (hj : j < 32) :
    p.t.head a i < p.t.head a j :=
  ascend lt hj (fun k hk => ((h.sides a ⟨k,by omega⟩).2.2.2.1 hk).2)

theorem before (a : Fin 2) (r : Peer) {i} (hi : i < 64) :
    let v := p.t.visit a r (i/2)
    p.t.host a i + 15 < p.t.tail a (i/2) ∧ p.t.tail a (i/2) ≤ p.t.tail a v.offer ∧
    p.t.tail a v.offer < v.observe ∧ v.observe < v.work ∧
    v.work + 210 < v.report ∧ v.report < v.scan ∧ v.scan < p.t.head a (i/2) := by
  obtain ⟨lo,_,high,u,_,w,z,_,_,_,_,_,_,_,_,_,b,_,_,c⟩ := h.cut a r (k:=i/2) (by omega)
  refine ⟨by unfold Fused.Plan.host Fused.Plan.tail;omega,?_,u,w,z,c,b⟩
  rcases Nat.eq_or_lt_of_le lo with e|lt
  · exact Nat.le_of_eq (congrArg (p.t.tail a) e)
  exact Nat.le_of_lt (h.tailMono a lt high)

theorem grant (a : Fin 2) {i} (lo : 4 ≤ i) (hi : i < 64) :
    p.t.head a (i/2-2)+10 < p.t.host a i ∧ p.t.host a i < p.t.head a (i/2-1) := by
  have b : p.side a (i/2) := h.sides a ⟨_,by omega⟩
  obtain ⟨l,r⟩ := b.2.2.2.2 (by omega)
  unfold Fused.Plan.host;omega

theorem reuse (a : Fin 2) (r : Peer) {i j} (lt : i < j) (eq : i%4=j%4) (hj : j < 64) :
    let v := p.t.visit a r (i/2)
    v.scan < p.t.head a (j/2-2) ∧ p.t.head a (j/2-2)+10 < p.t.host a j := by
  refine ⟨?_,(h.grant a (by omega) hj).1⟩
  have scan := (h.before a r (i:=i) (by omega)).2.2.2.2.2.2
  rcases Nat.eq_or_lt_of_le (show i/2 ≤ j/2-2 by omega) with e|l
  · rwa [←e]
  exact Nat.lt_trans scan (h.headMono a l (by omega))

end Map.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
