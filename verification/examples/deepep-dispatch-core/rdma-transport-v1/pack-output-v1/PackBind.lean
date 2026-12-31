import PackLast
import OneComplete
import NvlBinding

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

open Prehead
variable {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {r : Peer} {cached : Bool}

namespace Pack
variable {x : Origins p L cached} {f : Frame x r} {h : Flow f}

-- No argument asserting the producer encoded the source identifier.
def assemble (a : Sender x) (r : Peer) (c : Channel (L.jobs r).length p e)
    (clock : c.stamp = x.stamp)
    (deposits : ∀ b, Deposit x r c b)
    (read : Lane → Nat → Fin 4 → E)
    (sites : ∀ l j, j < (L.jobs r).length → ∀ b,
      Slot.Generic c (deposits (header cached b)).slot j (read l j b))
    (base : Fin 2 → Nat) (disjoint : Split base (L.jobs r)) (row : Nat → Nat)
    (index : Cursor base (L.jobs r) (fun j => decode (fun b => e.readValue (read 0 j b))) row) :
    Frame x r :=
  ⟨c,clock,(x.z 0).x.ok,deposits,read,sites,a.headerValue r,base,disjoint,row,index⟩

-- Feed the old finite marker interface from the original X input.
theorem marker (a : Sender x) (r : Peer) (j : Nat) (hj : j < (L.jobs r).length) :
    incoming x r j = decode (fun i => a.row r j (Nvl.low i).val) := by
  apply congrArg decode
  funext i
  rw [a.origin r j hj,show (byte cached (Nvl.low i)).val = (Nvl.low i).val from rfl,
    wire,ite_eq_left (Nvl.low i).isLt]

-- This instance's logical maximum really is later than the last
-- inbound service. Rank, mask and X alone would give the wrong cut.
theorem laterThanX :
    One.ordinary.Use 0 (One.ordinary.load 0 3 true 3) ∧
    (∀ u, One.ordinary.Use 0 u → One.stamp u ≤ One.stamp (One.ordinary.load 0 3 true 3)) ∧
    (∀ b, One.stamp (One.flow.service b 0) < One.stamp (One.ordinary.load 0 3 true 3)) ∧
    One.e.cause (One.ordinary.load 0 3 true 3) (One.channel.queue.ack 1) := by
  refine ⟨.field 3 true 3,?_,fun _ => ?_,(One.exhibited.2.2.2.2 3 true 3).2⟩
  · intro u used
    cases used with
    | xByte b => exact (One.noLate (One.flow.get b 0 (by decide +kernel)).read rfl).1
    | rank l b => exact (One.noLate (One.frame.access l 0 (by decide +kernel) b).read rfl).1
    | maskByte l b => exact (One.noLate (One.remaining.access l 0 (by decide +kernel) b).read rfl).1
    | field k w b => exact (One.noLate (One.ordinary.access 0 (by decide +kernel) k w b).read rfl).1
  · change 5300 < 5750
    decide

#assert_proof_axioms assemble
#assert_proof_axioms marker
#assert_proof_axioms laterThanX
end Pack
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
