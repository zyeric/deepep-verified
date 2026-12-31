import CommVerify.Readers
import CommVerify.ProofAudit

namespace DeepEPTwoTarget

open CommVerify.Readers

/-- Two-target `report_prefix` clips the input ordinal at the first selected
operation with no observed store-read wait. The index into `selected` is an
output ordinal. Its value is the corresponding input ordinal. -/
def reportPrefix (count : Nat) (selected : List Nat) (scanned readObserved : Nat) : Nat :=
  min scanned (selected[readObserved]?.getD count)

def selectedInputs (count : Nat) (keep : Nat → Bool) : List Nat :=
  (List.range count).filter keep

theorem selectedInputs_ordered (count : Nat) (keep : Nat → Bool) :
    (selectedInputs count keep).Pairwise (· < ·) :=
  List.pairwise_filter.mpr (List.pairwise_lt_range.imp (fun lt _ _ => lt))

theorem reportPrefix_eq_beforePending {count scanned readObserved : Nat} {selected : List Nat}
    (inRange : scanned ≤ count) (ordered : selected.Pairwise (· < ·)) :
    reportPrefix count selected scanned readObserved = beforePending scanned (selected.drop readObserved) := by
  have suffix := ordered.drop (i := readObserved)
  have first := List.head?_drop (l := selected) (i := readObserved)
  rw [reportPrefix, ← first]
  cases part : selected.drop readObserved with
  | nil => simp [beforePending, Nat.min_eq_left inRange]
  | cons i rest =>
    rw [part] at suffix
    change min scanned i = beforePending scanned (i :: rest)
    exact (beforePending_eq_first (fun j hj => Nat.le_of_lt ((List.pairwise_cons.mp suffix).1 j hj))).symm

theorem reportPrefix_maximal {count scanned readObserved candidate : Nat} {selected : List Nat}
    (inRange : scanned ≤ count) (ordered : selected.Pairwise (· < ·)) :
    candidate ≤ reportPrefix count selected scanned readObserved ↔
      candidate ≤ scanned ∧ ∀ i ∈ selected.drop readObserved, candidate ≤ i := by
  rw [reportPrefix_eq_beforePending inRange ordered, le_beforePending_iff]

/-- The two-target publish gate tests strict input ordinal against the report
of this reader. A published selected output therefore has the corresponding
observed store-read wait when the report satisfies the report-prefix bound. -/
theorem publication_uses_matching_wait {count scanned readObserved reported q inputOrdinal : Nat}
    {selected : List Nat} (seen : selected[q]? = some inputOrdinal)
    (inRange : scanned ≤ count) (ordered : selected.Pairwise (· < ·))
    (bounded : reported ≤ reportPrefix count selected scanned readObserved)
    (mayPublish : inputOrdinal < reported) : q < readObserved := by
  by_cases waited : q < readObserved
  · exact waited
  · have pending : inputOrdinal ∈ selected.drop readObserved := by
      rw [List.mem_iff_getElem?]
      refine ⟨q - readObserved, ?_⟩
      rwa [List.getElem?_drop, show readObserved + (q - readObserved) = q by omega]
    have cap := (reportPrefix_maximal inRange ordered |>.mp bounded).2 inputOrdinal pending
    omega

/-- In the canonical good `report` branch, the same reader's input ordinal
bounds its report. Plug the exact clipped value into shared credit preservation. -/
theorem report_preserves_shared_credit {readers count : Nat} {c next : Credit readers}
    {scanned : Fin readers → Nat} (safe : c.Sound count scanned)
    {r : Fin readers} {selected : List Nat} {readObserved : Nat}
    (result : c.report r (reportPrefix count selected (scanned r) readObserved) = some next) :
    next.Sound count scanned :=
  safe.report (Nat.min_le_left _ _) result

/-- This is the retirement gate in the good two-target input. -/
def inputEnded (count : Nat) (selected : List Nat) (scanned reported published readObserved : Nat) : Bool :=
  decide (scanned = count ∧ reported = count ∧ published = selected.length ∧
    reportPrefix count selected scanned readObserved = scanned)

theorem retire_preserves_shared_credit {readers count : Nat} {c next : Credit readers}
    {scanned : Fin readers → Nat} (safe : c.Sound count scanned)
    {r : Fin readers} {selected : List Nat} {published readObserved : Nat}
    (result : c.retire r (inputEnded count selected (scanned r) (c.reported r) published readObserved) = some next) :
    next.Sound count scanned :=
  safe.retire (fun h => (of_decide_eq_true h).1) result

theorem all_selected_waited_at_retirement {count scanned reported published readObserved : Nat}
    {selected : List Nat} (inRange : ∀ i ∈ selected, i < count)
    (ordered : selected.Pairwise (· < ·))
    (ended : inputEnded count selected scanned reported published readObserved = true) :
    selected.length ≤ readObserved := by
  obtain ⟨done, _, _, finalReport⟩ := of_decide_eq_true ended
  have finalBound : count ≤ reportPrefix count selected scanned readObserved := by
    rw [finalReport, done]
    exact Nat.le_refl _
  have bound := (reportPrefix_maximal (Nat.le_of_eq done) ordered |>.mp finalBound).2
  by_cases waiting : selected.length ≤ readObserved
  · exact waiting
  · obtain ⟨i, rest, part⟩ : ∃ i rest, selected.drop readObserved = i :: rest := by
      cases part : selected.drop readObserved with
      | nil => exact False.elim (waiting (List.drop_eq_nil_iff.mp part))
      | cons i rest => exact ⟨i, rest, rfl⟩
    have pending : i ∈ selected.drop readObserved := by simp [part]
    exact False.elim (Nat.not_lt_of_ge (bound i pending) (inRange i (List.mem_of_mem_drop pending)))

/-- The input scan has reached three but the second selected operation (input
two) still lacks its read wait. An unclipped report admits it for publication. -/
theorem report_after_pull_allows_unwaited_output :
    reportPrefix 3 [0, 2] 3 1 = 2 ∧ ¬ (2 < reportPrefix 3 [0, 2] 3 1) ∧ (2 < 3) := by
  decide

#assert_proof_axioms reportPrefix_maximal
#assert_proof_axioms publication_uses_matching_wait
#assert_proof_axioms report_preserves_shared_credit
#assert_proof_axioms retire_preserves_shared_credit
#assert_proof_axioms all_selected_waited_at_retirement
#assert_proof_axioms report_after_pull_allows_unwaited_output

end DeepEPTwoTarget
