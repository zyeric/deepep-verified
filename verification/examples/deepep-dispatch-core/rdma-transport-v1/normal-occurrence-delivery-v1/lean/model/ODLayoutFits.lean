import ODLayoutSource
import ODLayoutRows
import EBSpec

/-!
An exact arithmetic interface for one pair of Q1 sources. Only the
consumer's use of the computed mask matters to this row bound. No
assumption on the batch size, queue depth or channel split is needed.
-/
namespace Q1.OccurrenceDelivery.LayoutSource
open Q1.Progress (Launch)
open Q1.Progress.Output (keys sourceKeys)

variable {B : Launch} {u : Q1.Progress.Output.DLayout.SharedInput B} {total : Nat}

def selectedRows (u : Q1.Progress.Output.DLayout.SharedInput B) (total : Nat) (d : Fin 2) (r : Fin 8) : Nat :=
  rankRows (Model.batch u) (total / 16) d r 0 + rankRows (Model.batch u) (total / 16) d r 1

theorem source_eq
    (used : ∀ s t, t < B.length s → ∀ d,
      B.mask s d t = mask d (total / 16) ((Model.batch u).idx (s,t)))
    (d : Fin 2) (r : Fin 8) (s : Src) :
    sourceKeys B d r s = (rankTokens (Model.batch u) (total / 16) d r s).map (fun t => (s,t)) := by
  unfold sourceKeys rankTokens
  apply congrArg (List.map (fun t => (s,t)))
  apply List.filter_congr
  intro t ht
  rw [used s t (List.mem_range.mp ht) d,mask,packed_bit]

theorem keys_length
    (used : ∀ s t, t < B.length s → ∀ d,
      B.mask s d t = mask d (total / 16) ((Model.batch u).idx (s,t)))
    (d : Fin 2) (r : Fin 8) :
    (keys B d r).length = selectedRows u total d r := by
  rw [keys,List.length_append,source_eq used d r 0,source_eq used d r 1,
    List.length_map,List.length_map]
  rfl

theorem fits_from_table
    (used : ∀ s t, t < B.length s → ∀ d,
      B.mask s d t = mask d (total / 16) ((Model.batch u).idx (s,t))) :
    (∀ d, Q1.Progress.Output.Evening.Fits B d) ↔
      ∀ d r, selectedRows u total d r ≤ 44739242 := by
  change (∀ d r, (keys B d r).length * 96 < 4294967296) ↔ _
  simp only [keys_length used,row_budget]

theorem fits_iff (h : Generated u total) :
    (∀ d, Q1.Progress.Output.Evening.Fits B d) ↔
      ∀ d r, selectedRows u total d r ≤ 44739242 :=
  fits_from_table h.used

theorem fits (h : Generated u total)
    (limit : ∀ d r, selectedRows u total d r ≤ 44739242) :
    ∀ d, Q1.Progress.Output.Evening.Fits B d :=
  (fits_iff h).mpr limit

theorem supplied_fits (u : Q1.Progress.Output.DLayout.SharedInput B) (total : Nat) :
    (∀ d, Q1.Progress.Output.Evening.Fits (launch u total) d) ↔
      ∀ d r, selectedRows u total d r ≤ 44739242 :=
  fits_from_table (u := supplied u total) (total := total) (fun _ _ _ _ => rfl)

#assert_proof_axioms source_eq
#assert_proof_axioms keys_length
#assert_proof_axioms fits_from_table
#assert_proof_axioms fits_iff
#assert_proof_axioms fits
#assert_proof_axioms supplied_fits
#print axioms fits_from_table
#print axioms fits
#print axioms supplied_fits
end Q1.OccurrenceDelivery.LayoutSource
