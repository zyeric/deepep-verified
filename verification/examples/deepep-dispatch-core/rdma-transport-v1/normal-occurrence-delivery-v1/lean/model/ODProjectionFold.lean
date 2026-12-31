import ODProjected

/-! Lift the lane decoder to a receiver ledger indexed by domain.
The carrier may depend on the domain. Indices are native row numbers,
independent of the outer and inner positions in the two lists. -/
namespace Q1.OccurrenceDelivery.SourceCall

theorem scanLedger {α : Fin 2 → Type} (ledger : ∀ z, List (α z))
    (row : ∀ z, α z → Row) (number : ∀ z, α z → Nat)
    (idx wt : ∀ z, α z → Pos → ByteView.Load)
    (seen : ∀ z a i, ByteView.decode (idx z a i) (wt z a i) =
      some ((row z a).dst,number z a,i,(row z a).idx i,(row z a).weightBits i)) :
    ((List.finRange 2).flatMap fun z =>
      (ledger z).flatMap fun a => scan (idx z a) (wt z a)) =
    (received ((List.finRange 2).flatMap fun z => (ledger z).map (row z))).map project := by
  simp only [received,List.flatMap_assoc,List.flatMap_map,List.map_flatMap]
  apply congrArg (fun f => (List.finRange 2).flatMap f)
  funext z
  apply congrArg (fun f => (ledger z).flatMap f)
  funext a
  exact scan_eq (r := row z a) (j := number z a) (idx := idx z a) (wt := wt z a) (seen z a)

#print axioms scanLedger
end Q1.OccurrenceDelivery.SourceCall
