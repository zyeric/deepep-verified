import PackBind

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Prehead
variable {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {r : Peer}

namespace Pack
variable {x : Origins p L false} {f : Frame x r} {h : Flow f}

def signed (bits : Nat) : Int :=
  if bits < 9223372036854775808 then bits else (bits : Int) - 18446744073709551616

-- A specification over signed global IDs. Membership is checked
-- independently of the destination kernel's computed result.
def spec (lo n : Nat) (i : Int) (bits : Nat) : Int × Nat :=
  if (lo : Int) ≤ i ∧ i < (lo : Int) + n then (i-lo,bits) else (-1,0)

theorem signedResult (lo n id w : Nat) (fit : lo+n < 2147483648) (ok : admissible id) :
    (signed (localize lo n id),filterWeight (localize lo n id) w) = spec lo n (signed id) w := by
  unfold localize signed filterWeight spec
  unfold admissible invalid at *
  (repeat' split) <;> first | omega | (apply Prod.ext <;> simp <;> omega)

theorem Ordinary.functional (o : Ordinary h) (a : Sender x) (proof : o.Complete a)
    (j : Nat) (hj : j < (L.jobs r).length) (k : Fin 4) :
    (signed (e.readValue (o.out.read (f.row j) (key k false))),
      e.readValue (o.out.read (f.row j) (key k true))) =
      spec (beginAt o.dst r o.count) o.count (signed (a.row r j (1544+k.val)))
        (a.row r j (1548+k.val)) := by
  obtain ⟨left,right⟩ := proof.topk j hj k
  rw [left,right]
  have valid : Legal false (a.row r j) := a.legal _ _ (Sender.range x r j hj)
  apply signedResult _ _ _ _ _ (valid.2.2 rfl k k.isLt).1
  unfold beginAt
  rw [← Nat.succ_mul]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 8*o.dst.val+r.val+1 ≤ 16))
  rw [Nat.mul_comm]
  exact o.size.2

#assert_proof_axioms Ordinary.functional
end Pack
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
