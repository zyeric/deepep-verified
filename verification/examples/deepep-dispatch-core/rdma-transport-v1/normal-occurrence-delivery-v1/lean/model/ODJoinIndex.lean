import ODDelivery

/-! Locate an occurrence by the index of the receiver's ledger row.
    The row key retains the absolute token. A repeated expert at another
    TopK position can occupy the very same row. -/
namespace Q1.OccurrenceDelivery.SourceCall

variable {b : Batch} {l : Layout} {rows : List Row} {x : Entry} {i j : Nat}
    {r s : Row}

/-- A unique row key determines the list offset even if field values collide. -/
theorem keyIndex (once : (rows.map Row.key).Nodup)
    (left : rows[i]? = some r) (right : rows[j]? = some s) (eq : r.key = s.key) :
    i = j ∧ r = s := by
  have atI : (rows.map Row.key)[i]? = some r.key := by
    rw [List.getElem?_map, left]; rfl
  have atJ : (rows.map Row.key)[j]? = some r.key := by
    rw [List.getElem?_map, right, eq]; rfl
  have equal := (once.getElem?_inj (List.getElem?_eq_some_iff.mp atI).choose).mp
    (atI.trans atJ.symm)
  subst j
  exact ⟨rfl, Option.some.inj (left.symm.trans right)⟩

/-- The list offset and the value at the precise input position occur together. -/
def Cell (l : Layout) (rows : List Row) (x : Entry) (i : Nat) (r : Row) : Prop :=
  rows[i]? = some r ∧ r.key = (owner l x.expert, x.tok) ∧
  r.atPos x.pos = some (encode l x) ∧
  ∀ j s, rows[j]? = some s → s.key = (owner l x.expert, x.tok) → j = i ∧ s = r

theorem chooseCell (route : Routing b l) (obs : RowsOK b l rows) (hx : x ∈ sent b) :
    ∃ i r, Cell l rows x i r := by
  obtain ⟨r,mem,key,hit⟩ := DeliveryProof.locate route obs hx
  obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨i,r,here,key,hit,fun _ _ there other =>
    keyIndex obs.once there here (other.trans key.symm)⟩

/-- Erased payload equality cannot collapse two input positions. When
    both visit the same destination, only the row is shared. -/
theorem sameRow {y : Entry} (a : Cell l rows x i r) (b' : Cell l rows y j s)
    (tok : x.tok = y.tok) (dst : owner l x.expert = owner l y.expert)
    (pos : x.pos ≠ y.pos) :
    i = j ∧ r = s ∧ encode l x ≠ encode l y := by
  have key := a.2.1
  rw [tok,dst] at key
  obtain ⟨ij,rs⟩ := b'.2.2.2 i r a.1 key
  exact ⟨ij,rs,fun eq => pos (congrArg Wire.pos eq)⟩

#print axioms keyIndex
#print axioms Cell
#print axioms chooseCell
#print axioms sameRow
end Q1.OccurrenceDelivery.SourceCall
