import O1Entry
import ODAddressPair

/-!
Bind the two source segments to the original Actual item. Channel start
comes from the encoded metadata, and used counts selected records before
this ticket. Neither number is computed from the observed payload.
-/
namespace Q1.Progress.Output.ReceiveKey
open Q1.OccurrenceDelivery (Dest Pos)
open Q1.OccurrenceDelivery.Physical
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

def start (B : Launch) (d : D) (r : R) (e : Item) : Nat :=
  (N9.ForwarderBatch.decodePrefix (B.words e.point.channel d r e.source).nvlStart).toNat

def used (B : Launch) (d : D) (r : R) (e : Item) : Nat :=
  N9.CoordinatorWindow.hits ((B.slice e.point.channel).cfg d r) e.source e.ticket

def globalRow (p : Prefix) (g : Fin 8) (B : Launch) (d : D) (r : R) (e : Item) :=
  p.startAt (sourceRank e.source g) + start B d r e + used B d r e

def Counts (p : Prefix) (g : Fin 8) (B : Launch) (d : D) (r : R) :=
  Across p g (sourceKeys B d r 0) (sourceKeys B d r 1)

theorem tags (B : Launch) (d : D) (r : R) (s : S) : Tagged s (sourceKeys B d r s) := by
  intro key hit
  obtain ⟨tok,_,rfl⟩ := List.mem_map.mp hit
  rfl

variable {B : Launch} {d : D} {r : R} {g : Fin 8} {e : Item}
    {v : Pair.Trace B} {m : Nat} {p : Prefix}

theorem actualPlacement (actual : Actual v d r m e) (sizes : Counts p g B d r) :
    Placement p g e.source (e.row B d r) (start B d r e) (used B d r e) :=
  place (tok := (e.key B).2) sizes (tags B d r 0) (tags B d r 1) actual.source rfl

theorem physicalLookup (actual : Actual v d r m e) (sizes : Counts p g B d r) :
    (p.pick (globalRow p g B d r e)).bind
      (fun z => if z.1 = g then (keys B d r)[z.2]? else none) = some (e.key B) := by
  have inv : p.pick (globalRow p g B d r e) = some (g,e.row B d r) :=
    (actualPlacement actual sizes).inverse
  rw [inv,Option.bind_some]
  rw [ite_eq_left rfl]
  exact actual.source

theorem actualAddress (actual : Actual v d r m e) {P : Prefixes} {t : Table}
    (sizes : Counts (P (d,r)) g B d r) (sep : Separate t)
    (room : (P (d,r)).before 16 ≤ t.rows (d,r)) {a b : Raw} {i : Pos}
    (tr : Touch t a b (d,r) (globalRow (P (d,r)) g B d r e) i) :
    addressPair t P a b = some (g,(d,r),e.row B d r,i) :=
  fromTouch sep room (actualPlacement actual sizes) tr

theorem prefixWidth (sizes : Counts p g B d r) (fits : (keys B d r).length * 96 < 2^32)
    (s : S) (n : Nat) (inside : n ≤ p.count (sourceRank s g)) : PrefixInt n ∧ n ≤ 44739242 :=
  channelWidth sizes fits s inside

#assert_proof_axioms tags
#assert_proof_axioms actualPlacement
#assert_proof_axioms physicalLookup
#assert_proof_axioms actualAddress
#assert_proof_axioms prefixWidth
end Q1.Progress.Output.ReceiveKey
