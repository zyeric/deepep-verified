import ODSpec
import ODPartition
import ODMatch

/-!
Delivery of valid expert occurrences. Only the internal lists carry pos.
The output is a receiver expansion, independent of the sent enumeration.
-/
namespace Q1.OccurrenceDelivery
variable {b : Batch} {l : Layout} {rows : List Row}

namespace DeliveryProof

theorem eraseEncode (l : Layout) (x : Entry) :
    (encode l x).erase = dispatch l x.erase := rfl

/-- Even without the destination a retained internal source position
    occurs at most once. This is proved before erasing pos. -/
theorem outputOnce (route : Routing b l) (obs : RowsOK b l rows) :
    ((received rows).map fun w => (w.tok,w.pos)).Nodup := by
  have order := (tagged route obs).map (fun w => (w.tok,w.pos))
  rw [List.map_map] at order
  exact (sentOnce b).perm order.symm

theorem project (route : Routing b l) (obs : RowsOK b l rows) :
    (validReceived rows).Perm ((validSent b).map (dispatch l)) := by
  have order := (tagged route obs).map Wire.erase
  rw [List.map_map] at order
  unfold validSent validReceived
  rw [List.map_map]
  exact order

/-- Each predicate on the observable message has the same multiplicity
    after erasure. This includes equality to one specified message. -/
theorem countWhere (route : Routing b l) (obs : RowsOK b l rows) (test : Message → Bool) :
    (validReceived rows).countP test = ((validSent b).map (dispatch l)).countP test :=
  (project route obs).countP_eq test

theorem bounds (route : Routing b l) (obs : RowsOK b l rows)
    {w : Wire} (member : w ∈ received rows) :
    w.localExpert < l.width w.dst ∧ w.localExpert < 2147483648 ∧ w.weightBits < 4294967296 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((correspondence route obs w).mp member)
  exact Partition.local_bounds route hx

end DeliveryProof

/-- Local routing and the three row facts suffice. The permutation and
    inverse are outputs, and no order or uniqueness of payloads is needed. -/
theorem deliver (route : Routing b l) (obs : RowsOK b l rows) : Delivery b l rows := by
  have publicOrder := DeliveryProof.project route obs
  have undo := inverse route
  obtain ⟨restored,length⟩ :=
    ListProofs.recover (dispatch l) (recover l) undo publicOrder
  exact ⟨DeliveryProof.tagged route obs,leftInv route,publicOrder,undo,restored,length⟩

#print axioms DeliveryProof.tokenOnce
#print axioms DeliveryProof.sendAt_iff
#print axioms DeliveryProof.sentOnce
#print axioms DeliveryProof.encodedOnce
#print axioms DeliveryProof.readIndex
#print axioms DeliveryProof.readOnce
#print axioms DeliveryProof.rowInBatch
#print axioms DeliveryProof.padding
#print axioms DeliveryProof.invalidPadding
#print axioms DeliveryProof.present
#print axioms DeliveryProof.origin
#print axioms DeliveryProof.locate
#print axioms DeliveryProof.correspondence
#print axioms DeliveryProof.tagged
#print axioms DeliveryProof.eraseEncode
#print axioms DeliveryProof.outputOnce
#print axioms DeliveryProof.project
#print axioms DeliveryProof.countWhere
#print axioms DeliveryProof.bounds
#print axioms deliver
end Q1.OccurrenceDelivery
