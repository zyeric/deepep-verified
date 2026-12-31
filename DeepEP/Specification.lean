import ODSpec

/-! 1. What must arrive?

A token can choose several experts at a single destination. One row at
that destination represents all these choices. Compare selections, not
row counts. The specification imports the data model alone. -/
namespace DeepEP
set_option autoImplicit false
open Q1.OccurrenceDelivery

/-- The token key, TopK position, destination, local expert and weight
    bits travel together. Permutation allows the list order to change.
    For example, global expert 6 at position 1 on a rank starting at 4
    becomes local expert 2, still at position 1 with the original bits. -/
def TaggedDelivery (input : Batch) (partition : Layout) (rows : List Row) : Prop :=
  (received rows).Perm ((sent input).map (encode partition))

/-- After erasing the position, each expert selection must still be
    recoverable with its multiplicity. This is mathematical decoding. -/
def Recovery (input : Batch) (partition : Layout) (rows : List Row) : Prop :=
  ((validReceived rows).map (recover partition)).Perm (validSent input)

/-- Read all six fields of the actual Delivery record as one proposition.
    The first two keep positions. The last four erase positions. -/
def Delivered (input : Batch) (partition : Layout) (rows : List Row) : Prop :=
  TaggedDelivery input partition rows ∧
  (∀ x ∈ sent input, decode partition (encode partition x) = x) ∧
  (validReceived rows).Perm ((validSent input).map (dispatch partition)) ∧
  (∀ x ∈ validSent input, recover partition (dispatch partition x) = x) ∧
  Recovery input partition rows ∧
  (validReceived rows).length = (validSent input).length

theorem delivery_iff (b : Batch) (l : Layout) (rows : List Row) :
    Delivery b l rows ↔ Delivered b l rows := by
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f⟩
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f⟩

end DeepEP
