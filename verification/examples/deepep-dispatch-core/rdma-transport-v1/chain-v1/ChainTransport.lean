import ChainTime
import CommVerify.Transport
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

open CommVerify.Transport CommVerify.ProxySnapshot
namespace Channel
variable (a : Channel)
-- One target writer universe per domain, shared by all 8 header and
-- async readers. Only meaningful reads need Access. Addresses are byte
-- displacements in the allocation, with the allocation base removed.
structure Plane (s : D) (E : Type) where
  p : Program E Nat Nat
  x : Execution E Nat
  consistent : Consistent p x
  put : a.T s → ByteIx → E
  take : Reader → Bool → a.T s → ByteIx → E
  arrival : E → Nat
  view : Reader → Bool → a.T s → ByteIx → Lookup
  writer : ∀ i b, p.access (put i b) = .write ∧ ¬ p.initializes (put i b)
  complete : ∀ i b z, p.access z = .write → p.address z = p.address (put i b) →
    p.initializes z ∨ ∃ j t, z = put j t
  mono : ∀ u v, x.coherence u v → arrival u ≤ arrival v

def needed (r : Reader) (s : D) (i : a.T s) (b : ByteIx) (data : Bool) : Prop :=
  if data then (get a.p s i).mask.testBit r.val = true else 1536 ≤ b.val ∧ b.val < 1544

namespace Plane
variable {a} {s : D} {E : Type} (g : a.Plane s E)

def slice (r : Reader) (data : Bool) : Slice E Nat (a.n s) 1584 :=
  ⟨g.p,g.x,g.consistent,g.put,g.take r data,g.arrival,g.view r data,g.writer,g.complete,g.mono⟩

structure Land (ch : D) (value : Nat → ByteIx → Nat) : Prop where
  location : ∀ i b, g.p.address (g.put i b) = Walk.offset ch a.capacity s i + b.val
  write : ∀ i b, g.p.writeValue (g.put i b) = value i b
  after : ∀ (i : a.T s) b, (a.tx s i).admit ≤ g.arrival (g.put i b)
  network : ∃ f : Fabric, ∀ i : a.T s, ∃ m : Notice, m.applied f ∧ m.fenced f ∧
    i.val < m.limit ∧ m.flag ≤ (a.tx s i).posted ∧
    ∀ b, ∃ w : Segment, w.before m.marker ∧ Covered f w.work (g.arrival (g.put i b))

structure Look (c : a.Clock) : Prop where
  read : ∀ r data i b, a.needed r s i b data → CommVerify.Transport.Access (g.slice r data) i b
  offered : ∀ r data i b, a.needed r s i b data →
    (a.tx s ((a.rx r s i).upper-1)).posted ≤ (g.view r data i b).observed
  service : ∀ r data i b, a.needed r s i b data →
    (g.view r data i b).served = if data then c.serve r s i b else (a.rx r s i).inspect

variable {g} {ch : D} {value : Nat → ByteIx → Nat} {c : a.Clock}
theorem Land.arrives (l : g.Land ch value) (i : a.T s) (b : ByteIx) :
    g.arrival (g.put i b) ≤ (a.tx s i).posted := by
  obtain ⟨f,h⟩ := l.network
  obtain ⟨m,app,drain,_,time,all⟩ := h i
  obtain ⟨w,prior,home⟩ := all b
  exact Nat.le_trans (delivery prior app drain home) time

theorem Look.source (x : g.Look c) (l : g.Land ch value) (h : a.Valid) (r : Reader)
    (clock : c.Timed ch r) (data : Bool) (i : a.T s) (b : ByteIx)
    (act : a.needed r s i b data) :
    g.x.readsFrom (g.take r data i b) = g.put i b ∧
      g.x.readValue (g.take r data i b) = value i b := by
  rw [← l.write i b]
  apply resolve (x.read r data i b act)
  · obtain ⟨lo,hi,_⟩ := ((h.txOrder s).2.2 r).2 i
    exact Nat.le_trans (l.arrives i b) (Nat.le_trans
      (h.monotone s i _ (by omega) (by omega)) (x.offered r data i b act))
  · intro j t eq
    change g.p.address (g.put j t) = g.p.address (g.put i b) at eq
    rw [l.location,l.location] at eq
    obtain ⟨_,_,same,rfl⟩ := (Walk.aliases _ _ _ _ _ _ _ h.cap _ _).mp eq
    rcases Nat.lt_trichotomy j.val i.val with old|now|later
    · right; left
      have edges := (h.window s r j).2
      exact Nat.lt_of_le_of_lt (l.arrives j t) (Nat.lt_trans edges.1
        (Nat.lt_trans edges.2 (Nat.lt_of_lt_of_le (h.earlier s r j i old same) (l.after i t))))
    · left;rw [Fin.ext now]
    · right;right
      have pair := clock.reuse s i j t h later same.symm
      apply Nat.lt_of_lt_of_le _ (l.after j t)
      change (g.view r data i t).served < _
      rw [x.service r data i t act]
      cases data
      · exact pair.1
      · exact pair.2 act

#assert_proof_axioms Look.source
end Plane
end Channel
end CommVerify.DeepEP.Normal.Chain
