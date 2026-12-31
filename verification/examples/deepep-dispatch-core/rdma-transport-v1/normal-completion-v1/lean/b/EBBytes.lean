import EBSpec
import O1Bytes

/-! Padding in Direct.Bytes is indexed by original native token. The
channel packing function is indexed by RDMA ticket. Translate through
the actual stream, never by treating a ticket as an original token. -/
namespace Q1.Progress.Output.Evening
open CommVerify.DeepEP.Normal
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}

def Payload.ofBytes (x : Direct.Bytes B d) : Payload B d where
  src := x.src
  lo := x.lo
  experts := x.experts
  pad c s i := x.pad s (Chain.get (Bridge.packets B d c) s i).token
  legal := x.legal
  mask := x.matchesMask

variable {x : Direct.Bytes B d} (z : Projection v n d (Payload.ofBytes x))

theorem Projection.atPacket (c s i) :
    let token := (Chain.get (z.plan.chan c).p s i).token
    (z.plan.packed c).value s i = Chain.packed s (x.src s token) (x.pad s token) := by
  have eq : (z.plan.chan c).p = Bridge.packets B d c := funext ((z.aligned 0).input.streams c)
  change Chain.packed s (z.plan.src s (Chain.get (z.plan.chan c).p s i).token) (z.plan.pad c s i) = _
  rw [z.src,z.pad,eq]
  rfl

theorem Projection.wire (row : Direct.Row v d n) {j : z.plan.Event row.r}
    (m : Bridge.Matches B d row.item z.plan row.r j) :
    Chain.unpack ((z.plan.packed j.1).value row.item.source row.item.ticket) = x.wire row := by
  have eq : (Chain.get (z.plan.chan j.1).p row.item.source row.item.ticket).token =
      (row.item.key B).2 := by
    rw [← m.1,Chain.get,(z.aligned row.r).input.atTicket row.actual.member row.actual.locate]
    rfl
  rw [z.atPacket,eq]
  rfl

theorem Projection.spec (row : Direct.Row v d n) :
    Q.spec (z.plan.input row.r) (row.item.key B).1 (row.item.key B).2 = x.value row := by
  unfold Safe.Plan.input
  rw [z.src,z.lo,z.experts]
  rfl

#assert_proof_axioms Projection.atPacket
#assert_proof_axioms Projection.wire
#assert_proof_axioms Projection.spec
#print axioms Projection.wire
end Q1.Progress.Output.Evening
