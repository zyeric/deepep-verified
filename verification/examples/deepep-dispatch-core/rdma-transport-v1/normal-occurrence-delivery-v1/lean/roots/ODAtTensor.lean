import ODAtCall
import ODLayoutTensorCall

/-! Keep the caller's trace and polling execution. The two adapters differ
only in how they obtain room for the selected rows. -/
namespace Q1.OccurrenceDelivery.SourceCall.Choices

open CommVerify.EventGraph (Execution)
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open LayoutSource
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

variable {a : Tensor.Arrays} {E : Nat} (h : Tensor.Guards E) (ok : Tensor.Domain a E)
    (lag : Fin 3) (pad : Tensor.Padding)

/-- At each reader, each original token contributes at most one row. -/
theorem tensorAtLength (room : a.length 0 + a.length 1 ≤ 44739242)
    {v : Pair.Trace (Tensor.app a E lag)} {X : Execution Pulse.Node Nat}
    (cold : v.state 0 = Pair.initial (Tensor.app a E lag)) (log : Poll.Stream v X) :
    let B := Tensor.app a E lag
    let u := Tensor.supply h ok lag pad
    Model.batch u = Tensor.batch a ∧ LayoutSource.Channel.Split B ∧
      (∀ s ch d r, Notify.written (Tensor.batch a) (Tensor.raw a) E s ch d r = B.words ch d r s) ∧
      ∃ fit : ∀ d, Q1.Progress.Output.Evening.Fits B d,
        AtResult u fit v X ↔ Conditions v := by
  intro B u
  have same : Model.batch u = Tensor.batch a := Tensor.restored h ok lag pad
  have src : Generated u E := Tensor.generated h ok lag pad
  have budget (d : D) (r : R) : selectedRows u E d r ≤ 44739242 := by
    unfold selectedRows
    rw [same]
    exact Nat.le_trans (Nat.add_le_add (rankRows_bound (Tensor.batch a) (E / 16) d r 0)
      (rankRows_bound (Tensor.batch a) (E / 16) d r 1)) room
  exact ⟨same,Tensor.shape a E lag,Tensor.metadata a E lag,LayoutSource.fits src budget,
    Q1.OccurrenceDelivery.SourceCall.atStream u src budget cold log⟩

variable {c : ReceiveKey.Bit.Capture} {g : Fin 8}

/-- The caller may instead bound the actual row count of each reader by
binding the selected peer's two physical source segments. -/
theorem tensorAtPeer {bs : Budget.World}
    (input : bs g = Tensor.batch a)
    (peers : ∀ d r, ReceiveKey.PeerPrefix (c.prefixes (d,r)) (Budget.rows bs (E/16) d r) g)
    (room : ∀ d r, ((c.prefixes (d,r)).atPeer g).total ≤ 44739242)
    {v : Pair.Trace (Tensor.app a E lag)} {X : Execution Pulse.Node Nat}
    (cold : v.state 0 = Pair.initial (Tensor.app a E lag)) (log : Poll.Stream v X) :
    let B := Tensor.app a E lag
    let u := Tensor.supply h ok lag pad
    Model.batch u = Tensor.batch a ∧ LayoutSource.Channel.Split B ∧
      (∀ s ch d r, Notify.written (Tensor.batch a) (Tensor.raw a) E s ch d r = B.words ch d r s) ∧
      (∀ d r, ReceiveKey.Counts (c.prefixes (d,r)) g B d r) ∧
      ∃ fit : ∀ d, Q1.Progress.Output.Evening.Fits B d,
        AtResult u fit v X ↔ Conditions v := by
  intro B u
  have same : Model.batch u = Tensor.batch a := Tensor.restored h ok lag pad
  have src : Generated u E := Tensor.generated h ok lag pad
  have used : Original.Bound u (Tensor.raw a) E := Tensor.bound h ok lag pad
  have cons : LayoutSource.Channel.Consumes (bs g) (Tensor.raw a) E B := by
    rw [input,← same]
    exact used
  have counts (d : D) (r : R) : ReceiveKey.Counts (c.prefixes (d,r)) g B d r :=
    ReceiveKey.countsOfPeerPrefix (p := c.prefixes (d,r)) (bs := bs)
      (g := g) (d := d) (r := r) cons (peers d r)
  have budget (d : D) (r : R) : selectedRows u E d r ≤ 44739242 := by
    have rows : (Output.keys B d r).length = selectedRows u E d r :=
      LayoutSource.keys_length (u := u) (total := E) src.used d r
    have observed := ReceiveKey.peerTotalOfCounts (counts d r)
    rw [← rows,← observed]
    exact room d r
  exact ⟨same,Tensor.shape a E lag,Tensor.metadata a E lag,counts,LayoutSource.fits src budget,
    Q1.OccurrenceDelivery.SourceCall.atStream u src budget cold log⟩

#assert_proof_axioms tensorAtLength
#assert_proof_axioms tensorAtPeer
end Q1.OccurrenceDelivery.SourceCall.Choices
