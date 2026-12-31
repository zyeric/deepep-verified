import PulseData
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Shape.Valid
variable {s : Shape} (h : s.Valid)
include h

theorem batch (k : Nat) (hk : k < s.m) : s.scanOK k := h.scans ⟨k,hk⟩
theorem hit (j : Nat) (hj : j < s.n) : s.hitOK j := h.hits ⟨j,hj⟩

theorem bounds (k : Nat) (hk : k < s.m) :
    s.start k ≤ s.upper k ∧ s.upper k ≤ s.start k+2 ∧ s.upper k ≤ s.n ∧
    0 < s.reserve k ∧ s.reserve k < s.post k ∧ s.grant k ≤ s.start k ∧
    s.start k ≤ s.grant k+2 := by
  obtain ⟨a,b,c,d,e,_,_,f,g,_⟩ := h.batch k hk
  exact ⟨a,b,c,d,e,f,g⟩

theorem place (j : Nat) (hj : j < s.n) :
    s.own j < s.m ∧ s.start (s.own j) ≤ j ∧ j < s.upper (s.own j) ∧
    j < s.seen j ∧ s.seen j ≤ j+4 ∧ s.paid (s.seen j) ∧
    s.done j = s.ack (s.seen j) := by
  obtain ⟨a,b,c,d,e,f,_,g,_⟩ := h.hit j hj
  exact ⟨a,b,c,d,e,f,g⟩

theorem next {i k} (lt : i < k) (hk : k < s.m) :
    s.upper i ≤ s.start k ∧ s.post i < s.reserve k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have eq : s.start (k+1) = s.upper k := by simp [start]
    have after : s.post k < s.reserve (k+1) :=
      (h.batch _ hk).2.2.2.2.2.1 (by omega)
    rw [eq]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with same|less
    · subst i; exact ⟨Nat.le_refl _,after⟩
    have := ih less (by omega)
    have := h.bounds k (by omega)
    omega

theorem locate {j k} (hj : j < s.n) (_hk : k < s.m) (gt : j < s.upper k) :
    s.own j ≤ k := by
  have b := h.place j hj
  apply Nat.le_of_not_gt
  intro bad
  have := h.next (i:=k) (by omega) b.1
  omega

theorem order {i j} (le : i ≤ j) (hj : j < s.n) :
    s.seen i ≤ s.seen j ∧ s.done i ≤ s.done j ∧
      (s.seen i < s.seen j → s.done i < s.done j) := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i;omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · omega
    have prev := ih (by omega) (by omega)
    obtain ⟨_,_,_,_,_,_,_,now,edge,_⟩ := h.hit _ hj
    simp only [Nat.add_sub_cancel] at edge
    obtain ⟨a,b⟩ := edge (by omega)
    have old := (h.place j (by omega)).2.2.2.2.2.2
    rcases Nat.eq_or_lt_of_le a with same|step
    · rw [← same] at now ⊢
      omega
    obtain ⟨eq,gt⟩ := b step
    change s.seen j = j+1 at eq
    rw [eq] at old
    omega

theorem heads {a b} (ha : s.paid a) (hb : s.paid b) (lt : a < b) :
    s.ack a < s.ack b := by
  obtain ⟨p,_,eq⟩ := ha
  obtain ⟨q,m,val⟩ := hb
  exact (h.order (i:=a-1) (j:=b-1) (by omega) (by omega)).2.2 (by omega)

theorem preceding {j a} (lt : j < a) (paid : s.paid a) :
    s.seen j ≤ a ∧ s.done j ≤ s.ack a := by
  obtain ⟨_,b,e⟩ := paid
  obtain ⟨u,v,_⟩ := h.order (i:=j) (j:=a-1) (by omega) (by omega)
  exact ⟨by omega,v⟩

theorem fresh {k} (hk : k < s.m) (req : s.needHead k) :
    let g := s.grant k
    s.origin k = k ∧ s.paid g ∧ g < s.n ∧
    s.ack g < s.reserve k ∧ s.reserve k < s.ack (s.seen g) := by
  have v := (h.batch k hk).2.2.2.2.2.2.2.2.2.1
  rwa [ite_eq_left req] at v

theorem credit (j : Nat) (lo : 4 ≤ j) (hj : j < s.n) :
    let k := s.own j
    let g := s.grant k
    let p := s.origin k
    p ≤ k ∧ s.needHead p ∧ s.grant p = g ∧ s.paid g ∧ g < s.n ∧
    s.ack g < s.reserve p ∧ s.reserve p ≤ s.reserve k ∧ j < g+4 := by
  have pos := h.place j hj
  have b := h.bounds _ pos.1
  obtain ⟨le,req,eq⟩ := (h.batch _ pos.1).2.2.2.2.2.2.2.2.2.2.1 (by omega)
  have v := h.fresh (Nat.lt_of_le_of_lt le pos.1) req
  dsimp only at v ⊢
  rw [eq] at v
  refine ⟨le,req,eq,v.2.1,v.2.2.1,v.2.2.2.1,?_,by omega⟩
  rcases Nat.eq_or_lt_of_le le with e|lt
  · rw [e];omega
  have := (h.next lt pos.1).2
  have := h.bounds _ (Nat.lt_of_le_of_lt le pos.1)
  omega

theorem cuts {a k} (paid : s.paid a) (hit : s.eligible a k) :
    s.post k < s.point k ∧ (k+1 < s.m → s.point k < s.post (k+1)) ∧
    s.point k < s.ack a ∧
    ((s.row (a-1)).lo > 0 → s.ack (s.row (a-1)).lo < s.point k) := by
  obtain ⟨hk,rfl,lt⟩ := hit
  exact (h.batch k hk).2.2.2.2.2.2.2.2.2.2.2.2 paid lt

theorem seed : s.Picks (fun a => (s.row (a-1)).seed) := by
  rintro a ⟨p,m,e⟩
  have t := (h.hit (a-1) (by omega)).2.2.2.2.2.2.1
  rwa [e] at t

end Shape.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
