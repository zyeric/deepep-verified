import BOneRun

namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
open Execute (actual)
variable {B : Launch} {fuel : Nat}

noncomputable def currentLines (B : Launch) : Lines (actual B) :=
  paths rfl (execute B)

theorem standard (B : Launch) :
    Result (actual B) ∧ Contract (actual B) ∧ Eventually (Settled (actual B) (currentLines B)) ∧
    ∀ i, ∃ m, FixedCompletion B (tape (actual B).offer i) ((actual B).state i) (actual B) m := by
  have h := oneRun (actual B) rfl
  have fair := Execute.fair B
  exact ⟨h,h.iffFair.mp fair,forever rfl _ fair,(h.fair fair).2.2.2 (execute B)⟩

theorem counted (ok : ∀ c, (Meter.measure B c fuel).complete = true) :
    let l := currentLines B
    let w := actual B
    let n := Meter.horizon B fuel
    let entries := (Meter.measure B 0 fuel).active ++ (Meter.measure B 1 fuel).active
    (∀ j, Settled w l j ↔ n ≤ j) ∧ entries.Nodup ∧ List.Perm entries (Potential.changes w 0 n) ∧
    (∀ i, i ∈ entries ↔ Advance w (w.offer i).channel i) ∧
    (∀ i, i ∈ entries → let c := (w.offer i).channel
      Lift.LocalJoin (w.channel c) i ∨
      ∃ d, ∀ j, i < j → Lift.Recorded (w.channel c) c d i ((l.line c d).point j).frames) := by
  obtain ⟨_,first,unique,perm,occur⟩ := Meter.checked ok
  exact ⟨fun j => ⟨fun done => (first j).mp done.complete.1.toEnd,
    fun le => settle rfl _ ((first j).mpr le)⟩,unique,perm,occur,fun i e =>
    (currentLines B).changes ((occur i).mp e)⟩

#assert_proof_axioms standard
#assert_proof_axioms counted
end Q1.Progress.Native.Joint.Mapping
