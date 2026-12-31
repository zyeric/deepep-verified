import BExecute
import O1Export
import O1Native
import O1Turnover

/-! The executable archive consumer is indexed by the very same B
checkpoint alternating trace. A successful flag belongs to that trace. -/
namespace Q1.Progress.Output.All

theorem schedule (B : Launch) : UsesTurns (Native.Joint.Execute.actual B) := by
  intro c
  funext i
  rw [cycle_eq]
  have h := Native.Joint.alternating (Native.Joint.Execute.started B) c
  split
  · rename_i same
    have s : Native.Joint.side i = c := Fin.ext same
    have t := Native.Joint.turnAt i
    rw [s] at t
    have e := h.offers (i/2)
    rw [t] at e
    exact e
  · rename_i other
    exact h.other i (fun eq => other (congrArg Fin.val eq))

theorem archiveReady {B : Launch} {n : Nat} (positive : 0 < n)
    (good : ∀ c, (report B c n).complete = true) :
    let v := Native.Joint.Execute.actual B
    Native.Joint.CompleteHistory v n ∧ ∀ d r, Result v d r n ∧
      ∀ e, Actual v d r n e → ∃ x, Line v d r n e x ∧ ∀ y, Line v d r n e y → y = x := by
  have finished := Native.Joint.completeAt (v := Native.Joint.Execute.actual B) rfl positive
    (report_ok rfl (schedule B) good).1
  exact ⟨finished,(integrated rfl finished.toEnd.done).2⟩

theorem consistent {B : Launch} {n} (c d r j data) :
    (readout B c d r (evaluate B c n)).entries[j]? = some data ↔
      ∃ e, Actual (Native.Joint.Execute.actual B) d r n e ∧ e.point = ⟨c,j⟩ ∧
        encoded B d r e = data :=
  serialized_iff rfl (schedule B) _ _ _ _ _ _

theorem actualArchive {fuel}
    (ok : (Native.Joint.Execute.run "Q1" Routed.recorded fuel).complete = true) :
    let v := Native.Joint.Execute.actual Routed.recorded
    let n := (Native.Joint.Execute.run "Q1" Routed.recorded fuel).horizon
    ∀ d r, Result v d r n ∧
      ∀ e, Actual v d r n e → ∃ x, Line v d r n e x ∧ ∀ y, Line v d r n e y → y = x :=
  (integrated rfl (Native.Joint.Execute.honest ok).toEnd.done).2

#assert_proof_axioms consistent
#assert_proof_axioms actualArchive
#assert_proof_axioms schedule
#assert_proof_axioms archiveReady
#print axioms archiveReady
end Q1.Progress.Output.All
