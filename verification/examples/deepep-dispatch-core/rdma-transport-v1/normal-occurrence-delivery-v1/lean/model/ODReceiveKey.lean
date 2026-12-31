import O1InverseMerge
import O1InverseTables

namespace Q1.Progress.Output.ReceiveKey

variable {B : Launch} {v : Pair.Trace B} {d : D} {r : R} {n m : Nat}
    {e f : Item}

/-- The ticket is absolute within its source/domain/channel FIFO. -/
def tokenAtTicket (B : Launch) (d c : D) (s : S) (ticket : Nat) : Option Nat :=
  ((B.slice c).tokens d s)[ticket]?.map fun t => (B.slice c).first s + t

theorem ofTicket (actual : Actual v d r n e) :
    tokenAtTicket B d e.point.channel e.source e.ticket = some (e.key B).2 := by
  have ix := actual.locate
  let a := B.slice e.point.channel
  have found : (a.tokens d e.source)[e.ticket]? = some e.token := by
    rw [← ix, List.getElem?_eq_getElem (a.ticket_lt actual.member), a.lookup actual.member]
  unfold tokenAtTicket
  change ((a.tokens d e.source)[e.ticket]?).map _ = _
  rw [found] <;> rfl

/-- A consumed queue point suffices with the fixed original ledger.
The lookup rejects positions with no consumed row at this cut. -/
def keyAtPoint (v : Pair.Trace B) (d : D) (r : R) (n : Nat) (p : Point) : Option Key :=
  (recover v d r n p).map (Item.key B)

theorem ofPoint (cold : v.state 0 = Pair.initial B) (actual : Actual v d r n e) :
    keyAtPoint v d r n e.point = some (e.key B) := by
  rw [keyAtPoint, readItem cold actual] <;> rfl

theorem noPoint (cold : v.state 0 = Pair.initial B) {p : Point}
    (off : ¬ Consumed v d r n p) : keyAtPoint v d r n p = none := by
  rw [keyAtPoint, missing cold off] <;> rfl

/-- A dense output row is an address-space index, not the queue point. -/
theorem ofDense (actual : Actual v d r n e) :
    (keys B d r)[e.row B d r]? = some (e.key B) := actual.source

/-- The source-local NVL selected rank is sufficient if the source and
channel are also identified and the layout is fixed. -/
theorem ofSourceRank (left : Actual v d r n e) (right : Actual v d r m f)
    (source : e.source = f.source) (channel : e.point.channel = f.point.channel)
    (rank : (Inverse.indices B d r e).rank = (Inverse.indices B d r f).rank) :
    e.key B = f.key B := by
  apply congrArg (Item.key B)
  apply left.byRow right
  change base B d r e.source e.point.channel + (Inverse.indices B d r e).rank =
    base B d r f.source f.point.channel + (Inverse.indices B d r f).rank
  rw [source, channel, rank]

#assert_proof_axioms ofTicket
#assert_proof_axioms ofPoint
#assert_proof_axioms noPoint
#assert_proof_axioms ofDense
#assert_proof_axioms ofSourceRank
end Q1.Progress.Output.ReceiveKey
