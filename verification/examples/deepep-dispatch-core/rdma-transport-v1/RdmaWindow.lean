import CommVerify.Transport
import CacheConsumers
import CacheReset

namespace N9.Handoff.Cache.Fixed.Rdma
open CommVerify CommVerify.Transport CommVerify.ProxySnapshot

/-- Offsets within the chosen buffer. Equal address values have the
same offset. Distinct address spaces can use separate offset maps. -/
def position (cached : Bool) (i q b : Nat) :=
  Completion.slotAddress (i * 4 * stride cached) (stride cached) 4 q + b

theorem positionIndex (cached : Bool) (i q b : Nat) :
    position cached i q b = index .rdma cached i q b := by
  simp only [position, Completion.slotAddress, index, Nat.add_mul, Nat.mul_comm (stride cached)]

variable {ts : List Ticket} {E A : Type} {cached : Bool}
abbrev Ring (ts : List Ticket) (cached : Bool) (E A : Type) :=
  Slice E A ts.length (extent cached)

structure Layout (g : Ring ts cached E A) where
  offset : A → Nat
  injective : ∀ {a b}, offset a = offset b → a = b
  region : Fin (queues .rdma)
  layout : ∀ q b, offset (g.p.address (g.write q b)) =
    position cached region q.val b.val

variable {g : Ring ts cached E A}
theorem Layout.same (l : Layout (ts := ts) (cached := cached) g)
    {q j : Fin ts.length} {b t : Fin (extent cached)}
    (h : g.p.address (g.write j t) = g.p.address (g.write q b)) :
    j.val % 4 = q.val % 4 ∧ t = b := by
  have same := congrArg l.offset h
  rw [l.layout,l.layout,positionIndex,positionIndex] at same
  obtain ⟨_,slot,byte⟩ := (cells .rdma _ _ _ _ _ _ _ t.isLt b.isLt).mp same
  exact ⟨slot,Fin.ext byte⟩

/-- Both rings use the same admission and release boundary. The two
physical write arrival cuts need not coincide or precede the issue node. -/
structure Window (g : Ring ts cached E A) extends Layout (ts := ts) (cached := cached) g where
  check : Check ts
  inside : ∀ q b, ts[q].admit ≤ g.arrival (g.write q b) ∧
    g.arrival (g.write q b) ≤ ts[q].finish

namespace Window
variable (w : Window (ts := ts) (cached := cached) g)
include w

theorem earlier {q j : Fin ts.length} {b t : Fin (extent cached)}
    (lt : j.val < q.val) (slot : j.val % 4 = q.val % 4) :
    g.arrival (g.write j t) < g.arrival (g.write q b) :=
  Nat.lt_of_le_of_lt (w.inside j t).2
    (Nat.lt_of_lt_of_le (prior w.check j q lt slot) (w.inside q b).1)

theorem identify (q : Fin ts.length) (b : Fin (extent cached)) (a : Transport.Access g q b)
    (early : g.arrival (g.write q b) ≤ (g.view q b).observed)
    (endRead : (g.view q b).served ≤ ts[q].finish) : Exact g q b := by
  apply resolve a early
  intro j t addr
  obtain ⟨slot,rfl⟩ := w.same addr
  rcases Nat.lt_trichotomy j.val q.val with lt | eq | gt
  · exact .inr (.inl (w.earlier lt slot))
  · exact .inl (by rw [Fin.ext eq])
  · exact .inr (.inr (Nat.lt_of_le_of_lt endRead
      (Nat.lt_of_lt_of_le (prior w.check q j gt slot.symm) (w.inside j t).1)))

/-- Erase physical arrivals only after identifying the actual RF. A
write event has a unique ticket, so its projected timestamp is well-defined. -/
theorem uniqueTicket {q j : Fin ts.length} {b t : Fin (extent cached)}
    (eq : g.write j t = g.write q b) : j = q := by
  have slot := (w.same (congrArg g.p.address eq)).1
  rcases Nat.lt_trichotomy j.val q.val with lt | same | gt
  · exact (Nat.ne_of_lt (w.earlier lt slot) (congrArg g.arrival eq)).elim
  · exact Fin.ext same
  · exact (Nat.ne_of_lt (w.earlier gt slot.symm) (congrArg g.arrival eq.symm)).elim

omit w in
noncomputable def stamp (ts : List Ticket) {k : Nat} (g : Slice E A ts.length k) (e : E) : Nat := by
  classical
  exact if h : ∃ q b, e = g.write q b then ts[h.choose].post else 0

theorem projected (q : Fin ts.length) (b : Fin (extent cached)) :
    stamp ts g (g.write q b) = ts[q].post := by
  have yes : ∃ j t, g.write q b = g.write j t := ⟨q,b,rfl⟩
  rw [stamp,dite_eq_left yes]
  exact congrArg (fun j : Fin ts.length => ts[j].post) (w.uniqueTicket yes.choose_spec.choose_spec.symm)

theorem newer {q : Fin ts.length} {b : Fin (extent cached)} {z : E}
    (co : g.x.coherence (g.write q b) z) : ts[q].finish < stamp ts g z := by
  obtain ⟨_,wr,addr⟩ := g.ok.coherenceTyped co
  rcases g.universeAt q b z wr addr.symm with init | ⟨j,t,rfl⟩
  · have back := g.ok.initializationCoherent wr (g.writer q b).1 addr.symm init (g.writer q b).2
    exact (g.ok.coherenceIrrefl _ (g.ok.coherenceTrans co back)).elim
  obtain ⟨slot,rfl⟩ := w.same addr.symm
  rw [w.projected]
  rcases Nat.lt_trichotomy j.val q.val with lt | eq | gt
  · exact (Nat.not_lt_of_ge (g.mono _ _ co) (w.earlier lt slot)).elim
  · rw [Fin.ext eq] at co
    exact (g.ok.coherenceIrrefl _ co).elim
  · exact Nat.lt_trans (prior w.check q j gt slot.symm) (w.check.1 j).2.1

end Window

/-- No assumptions about output/read equality or projected beforePost.
The memory functions, addresses, reads-from and proxy view are unchanged. -/
noncomputable def adapt {need : Nat → Nat → Prop}
    (w : Window (ts := ts) (cached := cached) g)
    (a : ∀ (q : Fin ts.length) (b : Fin (extent cached)), need q b →
      Transport.Access g q b ∧ (g.view q b).observed = ts[q].acquire ∧
      (g.view q b).served ≤ ts[q].finish ∧ Exact g q b) :
    Cells ts E A (extent cached) need where
  p := g.p
  x := g.x
  ok := g.ok
  write := g.write
  read := g.read
  arrival := Window.stamp ts g
  view := g.view
  writer := g.writer
  reader q b n := ⟨(a q b n).1.reader,(a q b n).1.location⟩
  cells := by
    intro q b z wr addr
    rcases g.universeAt q b z wr addr with init | ⟨j,t,rfl⟩
    · exact .inl init
    obtain ⟨slot,rfl⟩ := w.same addr
    exact .inr ⟨j,rfl,slot⟩
  order := by
    intro q j b early slot
    have before : g.arrival (g.write q b) < g.arrival (g.write j b) :=
      Nat.lt_of_le_of_lt (w.inside q b).2 (Nat.lt_of_lt_of_le early (w.inside j b).1)
    apply writeOrder _ before
    apply w.injective
    rw [w.layout,w.layout,position,position,Completion.slotAddress,Completion.slotAddress,slot]
  serial := by
    intro q b n z co
    obtain ⟨access,_,ended,rf,_⟩ := a q b n
    rw [rf] at co
    exact Nat.lt_of_le_of_lt (Nat.le_trans access.valid.2.2.1 ended) (w.newer co)
  arrived := by
    intro q b n
    obtain ⟨access,atCut,_,rf,_⟩ := a q b n
    rw [rf,w.projected]
    have valid := access.valid
    exact Nat.le_trans (Nat.le_of_lt (w.check.1 q).2.2.1)
      (atCut ▸ Nat.le_trans valid.1 valid.2.1)
  beforePost := by
    intro q b
    rw [w.projected]
    exact ⟨Nat.le_of_lt (w.check.1 q).2.1,Nat.le_refl _⟩
  accessWindow q b n := ⟨(a q b n).2.1,(a q b n).1.valid,(a q b n).2.2.1⟩
  importView q b n := (a q b n).1.fresh

#assert_proof_axioms Window.identify
#assert_proof_axioms adapt
end N9.Handoff.Cache.Fixed.Rdma
