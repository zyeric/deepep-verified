import PulseGraph
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Shape.Valid
variable {s : Shape} (h : s.Valid)
include h

variable {f : Nat → Nat} (pick : s.Picks f)
include pick

theorem edges (x old : Body) : s.Delivery (s.run x old f) where
  publish j hj c := (h.txBounds j hj).2
  ready j hj v := by
    have := (h.visible pick j hj).2
    have := h.rxBounds j hj v
    change 100*s.watch f (s.seen j) < s.rx j v
    omega
  depart j hj v := by
    have := (h.place j hj).2.2.2.2.2.2
    have := h.rxBounds j hj v
    change s.rx j v < 100*s.ack (s.seen j)+90
    omega
  reserve j lo hj c := by
    have := h.credit j lo hj
    have := h.txBounds j hj
    change 100*s.reserve (s.origin (s.own j)) < s.tx j
    omega

omit h in
theorem records (x old : Body) : s.Records (s.run x old f) :=
  ⟨fun _ pa => (pick _ pa).2.1,fun _ _ _ => rfl⟩

theorem putMono {i j} (lt : i < j) (same : i%4 = j%4) (hj : j < s.n) :
    s.tx i < s.tx j := by
  have bound : i < s.n := by omega
  have := h.txBounds i bound
  have := h.visible pick i bound
  have := h.rxBounds i bound (.idx 0)
  have := h.laterPut lt same hj (.idx 0)
  omega

theorem localOrder {u v} (link : PO s u v) : s.stamp f u < s.stamp f v := by
  cases link with
  | send i k lt hk =>
    have := h.next lt hk
    have := h.bounds k hk
    simp only [stamp];omega
  | fund p k le hk _ =>
    have := h.bounds k hk
    simp only [stamp]
    rcases Nat.eq_or_lt_of_le le with e|lt
    · rw [e];omega
    have := h.next lt hk
    have := h.bounds p (by omega)
    omega
  | gate i k lt hk _ =>
    have := h.next lt hk
    simp only [stamp];omega
  | submit a b pa pb le =>
    have := h.watchAt pick pa
    simp only [stamp]
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · omega
    have := h.heads pa pb lt
    omega
  | next a b pa pb lt =>
    have := h.priorCut pick pa pb lt
    simp only [stamp];omega
  | ordered a b pa pb lt =>
    have := h.heads pa pb lt
    simp only [stamp];omega

theorem legal {u} (rd : s.access u = .read) :
    s.access (s.source f u) = .write ∧ (s.source f u).cell = u.cell ∧
    s.stamp f (s.source f u) < s.stamp f u := by
  rcases s.reads rd with ⟨a,rfl,pa⟩|⟨k,rfl,hk,fresh⟩|⟨j,v,rfl,hj⟩
  · have lt := (pick a pa).1
    have := h.watchAt pick pa
    simp [access,source,lt,stamp,Op.cell];omega
  · obtain ⟨_,paid,_,lo,_⟩ := h.fresh hk fresh
    simp [access,source,paid,stamp,Op.cell];omega
  · have := h.txBounds j hj
    have := h.visible pick j hj
    have := h.rxBounds j hj v
    simp [access,source,hj,stamp,Op.cell];omega

theorem future {u w} (rd : s.access u = .read) (wr : s.access w = .write)
    (addr : (s.source f u).cell = w.cell) (later : s.stamp f (s.source f u) < s.stamp f w) :
    s.stamp f u < s.stamp f w := by
  rcases s.reads rd with ⟨a,rfl,pa⟩|⟨k,rfl,hk,need⟩|⟨j,v,rfl,hj⟩ <;>
    rcases s.writes wr with ⟨l,rfl,hl⟩|⟨b,rfl,pb⟩|⟨i,c,rfl⟩|⟨i,c,rfl,hi⟩ <;>
    simp only [Op.cell,source,stamp,Cell.slot.injEq] at addr later ⊢ <;> try contradiction
  · have gt : f a < l := by
      rcases Nat.lt_trichotomy (f a) l with e|e|e
      · exact e
      · rw [e] at later;omega
      have := h.next e (pick a pa).1
      have := h.bounds _ (pick a pa).1
      omega
    have := (h.watchAt pick pa).2.2 l gt hl
    omega
  · have pg := (h.fresh hk need).2.1
    have gt : s.grant k < b := by
      rcases Nat.lt_trichotomy (s.grant k) b with e|e|e
      · exact e
      · rw [e] at later;omega
      have := h.heads pb pg e
      omega
    have := h.headWindow hk need pb gt
    omega
  · rcases Nat.lt_trichotomy j i with e|e|e
    · exact h.laterPut e addr.1 hi v
    · subst i;omega
    have := h.putMono pick e addr.1.symm hj
    omega

end Shape.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
