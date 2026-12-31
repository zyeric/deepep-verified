import CommVerify.ProxySnapshot
import Window

namespace N9.Handoff.Cache
open CommVerify CommVerify.EventGraph CommVerify.ProxySnapshot

-- One observation per consumed ticket, one independent projection per
-- reader. Ordinals are cuts, never CUDA clocks. "returned" is the first
-- covering credit (or a terminal upper bound if the RDMA credit lags).
structure Ticket where
  head : Nat
  admit : Nat
  post : Nat
  acquire : Nat
  finish : Nat
  returned : Nat
  deriving Repr, DecidableEq

def Ticket.localOK (t : Ticket) (q : Nat) : Prop :=
  q < t.head + 4 ∧ t.admit < t.post ∧ t.post < t.acquire ∧
  t.acquire < t.finish ∧ t.finish < t.returned

instance (t : Ticket) (q : Nat) : Decidable (t.localOK q) := by
  unfold Ticket.localOK; infer_instance

-- If the sampled head covers q, a return covering q has already happened.
-- A stale head is allowed. The condition never mentions same-slot pairs.
def Check (ts : List Ticket) : Prop :=
  (∀ q : Fin ts.length, ts[q].localOK q.val) ∧
    ∀ q j : Fin ts.length, q.val < ts[j].head → ts[q].returned < ts[j].admit

instance (ts : List Ticket) : Decidable (Check ts) := by unfold Check; infer_instance

variable {ts : List Ticket}

theorem noFuture (h : Check ts) (q : Fin ts.length) : ts[q].head ≤ q.val := by
  apply Nat.le_of_not_gt
  intro bad
  have := h.2 q q (by omega)
  obtain ⟨_,_,_,_,_⟩ := h.1 q
  omega

theorem prior (h : Check ts) (q j : Fin ts.length) (older : q.val < j.val)
    (slot : q.val % 4 = j.val % 4) : ts[q].finish < ts[j].admit := by
  have can := (h.1 j).1
  have ret := h.2 q j (by omega)
  exact Nat.lt_trans (h.1 q).2.2.2.2 ret

-- Byte-level adapter for a single reader. "cells" covers every same-address
-- writer in this launch. All earlier layouts, including wider non-cached
-- packets, are represented by the memory supplied at launch.
structure Cells (ts : List Ticket) (E A : Type) (bytes : Nat) (need : Nat → Nat → Prop) where
  p : Program E A Nat
  x : Execution E Nat
  ok : Consistent p x
  write : Fin ts.length → Fin bytes → E
  read : Fin ts.length → Fin bytes → E
  arrival : E → Nat
  view : Fin ts.length → Fin bytes → Lookup
  writer : ∀ q b, p.access (write q b) = .write ∧ ¬ p.initializes (write q b)
  reader : ∀ (q : Fin ts.length) (b : Fin bytes), need q.val b.val → p.access (read q b) = .read ∧ p.address (read q b) = p.address (write q b)
  cells : ∀ q b z, p.access z = .write → p.address z = p.address (write q b) →
    p.initializes z ∨ ∃ j, z = write j b ∧ j.val % 4 = q.val % 4
  order : ∀ q j b, ts[q].finish < ts[j].admit → q.val % 4 = j.val % 4 →
    x.coherence (write q b) (write j b)
  serial : ∀ (q : Fin ts.length) (b : Fin bytes), need q.val b.val → SerialAt x arrival (read q b) (view q b)
  arrived : ∀ (q : Fin ts.length) (b : Fin bytes), need q.val b.val → arrival (x.readsFrom (read q b)) ≤ (view q b).served
  beforePost : ∀ q b, ts[q].admit ≤ arrival (write q b) ∧ arrival (write q b) ≤ ts[q].post
  accessWindow : ∀ (q : Fin ts.length) (b : Fin bytes), need q.val b.val → (view q b).observed = ts[q].acquire ∧
    (view q b).wellFormed ∧ (view q b).served ≤ ts[q].finish
  importView : ∀ (q : Fin ts.length) (b : Fin bytes), need q.val b.val → (view q b).reuse = false ∨ (view q b).imported

variable {E A : Type} {bytes : Nat}

theorem source (h : Check ts) {need : Nat → Nat → Prop}
    (m : Cells ts E A bytes need) (q : Fin ts.length) (b : Fin bytes) (active : need q.val b.val) :
    m.x.readsFrom (m.read q b) = m.write q b ∧
    m.x.readValue (m.read q b) = m.p.writeValue (m.write q b) := by
  obtain ⟨observed,well,finish⟩ := m.accessWindow q b active
  have valid := Lookup.sufficient well (m.importView q b active)
  rw [observed] at valid
  have arrived := Nat.le_trans (m.beforePost q b).2
    (Nat.le_trans (Nat.le_of_lt (h.1 q).2.2.1) valid)
  apply current m.ok (m.reader q b active).1 (excludeOlder (m.serial q b active) arrived)
  intro z wr addr
  have same := addr.trans (m.reader q b active).2
  rcases m.cells q b z wr same with init | ⟨j,rfl,slot⟩
  · exact .inr (.inl (m.ok.initializationCoherent wr (m.writer q b).1 same init (m.writer q b).2))
  rcases Nat.lt_trichotomy j.val q.val with lt | eq | gt
  · exact .inr (.inl (m.order j q b (prior h j q lt slot) slot))
  · exact .inl (by rw [Fin.ext eq])
  · right; right; intro bad
    have seen := m.arrived q b active
    rw [bad] at seen
    have after := prior h q j gt slot.symm
    exact (Nat.not_lt_of_ge (Nat.le_trans (m.beforePost j b).1 (Nat.le_trans seen finish))) after

#assert_proof_axioms noFuture
#assert_proof_axioms source
end N9.Handoff.Cache
