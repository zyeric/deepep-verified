import ChainCuts
import ChainTmaLocal
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

open Q.Tma
abbrev ByteIx := Fin 1584

namespace Channel
variable (a : Channel)
-- Per-byte service, not an atomic record read. The same clock binds the
-- forwarder transaction and the lookup used in the RDMA projection.
structure Clock where
  serve : Reader → D → Nat → ByteIx → Nat
  last : ∀ r, (a.queue r).I → Nat
  done : ∀ r, (a.queue r).I → Nat

namespace Clock
variable {a} (c : a.Clock)
def atHit (r : Reader) (j : (a.queue r).I) :=
  let x := a.selectedAt r j
  c.serve r x.1 x.2

def Timed (ch : D) (r : Reader) :=
  ∃ (t : Trace (a.queue r) 1584) (R : Rel 1584),
    Pipe t R ∧ TxMap (a.queue r) R (c.atHit r) (c.last r) (c.done r) (a.paid r) ∧
    ∀ j, (t.incoming j).source = (a.path r).source a.p r ch a.capacity j ∧
      (t.incoming j).destination = 0 ∧
      (t.outgoing j).copy.destination = inputBase (a.queue r) j

variable {c} {ch : D} {r : Reader}
theorem Timed.forward (x : c.Timed ch r) :
    ForwardAt (a.queue r) ((a.path r).source a.p r ch a.capacity)
      (c.last r) (c.done r) (a.paid r) := by
  obtain ⟨t,R,h⟩ := x
  exact ⟨t,R,_,h⟩

theorem Timed.before (x : c.Timed ch r) (s : D) (i : a.T s) (b : ByteIx)
    (h : a.Valid) (hit : (get a.p s i).mask.testBit r.val = true) :
    c.serve r s i b < (a.rx r s i).report := by
  obtain ⟨j,hj⟩ := ((h.route r).issued s i).mp ⟨i.isLt,hit⟩
  have endAt := x.forward.forward.before j
  obtain ⟨_,_,_,tx,_⟩ := x
  have edge := Nat.lt_of_le_of_lt ((tx.max j).1 b) endAt
  simpa only [atHit,paid,stamp,selectedAt,hj] using edge

theorem Timed.reuse (x : c.Timed ch r) (s : D) (i j : a.T s) (b : ByteIx)
    (h : a.Valid) (lt : i.val < j.val) (same : a.slot s i = a.slot s j) :
    (a.rx r s i).inspect < (a.tx s j).admit ∧
    ((get a.p s i).mask.testBit r.val = true →
      c.serve r s i b < (a.tx s j).admit) :=
  let e := h.earlier s r i j lt same
  ⟨Nat.lt_trans (h.window s r i).2.2 e,fun hit => Nat.lt_trans (x.before s i b h hit) e⟩
end Clock

def serial : a.Clock := ⟨fun r s i _ => (a.rx r s i).inspect+1,a.lastRead,a.full⟩

theorem serialTimed (ch : D) (r : Reader) (ok : a.spacing r) : a.serial.Timed ch r := by
  apply Forward.timed (a.queue r) (a.lastRead r) (a.full r) (a.paid r) _ _ _ (fun _ => false)
  · intro j;exact Nat.lt_succ_self _
  · exact fun j => (ok j).1
  · intro i j eq
    have lt : i.val+1 < (a.queue r).n := eq.symm ▸ j.isLt
    rw [show j = ⟨i.val+1,lt⟩ from Fin.ext eq.symm]
    exact (ok i).2 lt

#assert_proof_axioms serialTimed
#assert_proof_axioms Clock.Timed.reuse
end Channel
end CommVerify.DeepEP.Normal.Chain
