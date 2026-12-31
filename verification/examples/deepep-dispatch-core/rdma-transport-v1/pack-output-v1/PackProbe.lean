import PackClose

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Prehead
variable {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {r : Peer}

namespace Pack
variable {x : Origins p L false} {f : Frame x r} {h : Flow f}

-- Unsigned bit patterns at their declared widths. Each item contains
-- input, packing operands, pre/post-transform operands and readback.
structure Probe where
  rank : Nat
  id : Nat
  w : Nat
  sent : Nat
  sw : Nat
  arrived : Nat
  aw : Nat
  localId : Nat
  filtered : Nat
  seen : Nat
  bits : Nat

namespace Probe
def check (v : Probe) : Bool :=
  let i := localize (v.rank*2) 2 v.id
  v.rank < 16 && (v.id == invalid || v.id < 32) && v.w > 0 && v.w < 4294967296 &&
  v.sent == v.id % 4294967296 && v.sw == v.w &&
  v.arrived == v.sent && v.aw == v.sw && widen v.arrived == v.id &&
  v.localId == i && v.filtered == filterWeight i v.w &&
  v.seen == v.localId && v.bits == v.filtered

theorem compare (a : Sender x) (o : Ordinary h) (c : o.Complete a)
    (j : Nat) (hj : j < (L.jobs r).length) (k : Fin 4) (v : Probe)
    (valid : v.check = true) (loc : v.rank = 8*o.dst.val+r.val) (count : o.count = 2)
    (id : v.id = a.row r j (1544+k.val)) (w : v.w = a.row r j (1548+k.val)) :
    v.seen = e.readValue (o.out.read (f.row j) (key k false)) ∧
    v.bits = e.readValue (o.out.read (f.row j) (key k true)) := by
  obtain ⟨left,right⟩ := c.topk j hj k
  simp only [check,Bool.and_eq_true,beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨_,i⟩,f⟩,s⟩,b⟩ := valid
  rw [left,right,s,b,i,f,id,w,loc]
  unfold Ordinary.expected beginAt
  rw [count]
  exact ⟨rfl,rfl⟩

#assert_proof_axioms compare
end Probe
end Pack
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
