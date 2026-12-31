import ODSpec
import ODList

/-!
Internal occurrence indices. No equality or order on payloads is used.
A token is an absolute token within one source, not a channel offset.
-/
namespace Q1.OccurrenceDelivery.DeliveryProof
open ListProofs
variable {b : Batch} {l : Layout} {p : Tok} {k : Pos}
  {r : Row} {rows : List Row} {x : Entry} {w : Wire}

/-- The input identity is exactly source, token, and TopK position. -/
def inputSlot (e : Entry) : Tok × Pos := (e.tok,e.pos)

/-- The physical row key is still present when we show local uniqueness. -/
def readSlot (v : Wire) : Key × Pos := ((v.dst,v.tok),v.pos)

theorem tokenOnce (b : Batch) : (tokens b).Nodup := by
  unfold tokens
  refine blocks _ (List.nodup_finRange 2) ?_ ?_
  · intro s _
    apply mapOn _ List.nodup_range
    intro i _ j _ e
    exact congrArg Prod.snd e
  · intro a _ c _ y one two
    obtain ⟨i,_,eq₁⟩ := List.mem_map.mp one
    obtain ⟨j,_,eq₂⟩ := List.mem_map.mp two
    exact congrArg Prod.fst (eq₁.trans eq₂.symm)

/-- A convenient name for the fields of one input position.
    Its presence in the list is proved separately. -/
def atInput (b : Batch) (p : Tok) (k : Pos) : Entry :=
  ⟨p,k,b.idx p k,b.weightBits p k⟩

theorem sendAt_iff : sendAt b p k = some x ↔
    b.idx p k ≠ invalid ∧ atInput b p k = x := by
  by_cases h : b.idx p k = invalid
  · simp [sendAt,h]
  · rw [sendAt,ite_eq_right h]
    exact ⟨fun e => ⟨h,Option.some.inj e⟩,fun e => congrArg some e.2⟩

theorem sentOnce (b : Batch) : ((sent b).map inputSlot).Nodup := by
  unfold sent
  refine joinKeys _ _ (tokenOnce b) ?_ ?_
  · intro p _
    refine keepIndices _ _ (List.nodup_finRange 4) ?_
    intro i _ j _ x y one two same
    rw [← (sendAt_iff.mp one).2,← (sendAt_iff.mp two).2] at same
    exact congrArg Prod.snd same
  · intro a _ c _ x left y right same
    obtain ⟨i,_,one⟩ := List.mem_filterMap.mp left
    obtain ⟨j,_,two⟩ := List.mem_filterMap.mp right
    rw [← (sendAt_iff.mp one).2,← (sendAt_iff.mp two).2] at same
    exact congrArg Prod.fst same

theorem encodedOnce (b : Batch) (l : Layout) :
    (((sent b).map (encode l)).map readSlot).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_map]
  refine List.Pairwise.imp ?_ (List.pairwise_map.mp (sentOnce b))
  intro a c ne eq
  exact ne (congrArg (fun t : Key × Pos => (t.1.2,t.2)) eq)

theorem readIndex (hit : r.atPos k = some w) : readSlot w = (r.key,k) := by
  unfold Row.atPos at hit
  split at hit
  · rw [← Option.some.inj hit]
    rfl
  · contradiction

theorem readOnce (once : (rows.map Row.key).Nodup) :
    ((received rows).map readSlot).Nodup := by
  unfold received
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro row _
    apply List.pairwise_map.mp
    unfold Row.expand
    refine keepIndices _ _ (List.nodup_finRange 4) ?_
    intro i _ j _ u v one two same
    rw [readIndex one,readIndex two] at same
    exact congrArg Prod.snd same
  · refine List.Pairwise.imp ?_ (List.pairwise_map.mp once)
    intro a c ne u left v right same
    obtain ⟨i,_,one⟩ := List.mem_filterMap.mp left
    obtain ⟨j,_,two⟩ := List.mem_filterMap.mp right
    rw [readIndex one,readIndex two] at same
    exact ne (congrArg Prod.fst same)

end Q1.OccurrenceDelivery.DeliveryProof
