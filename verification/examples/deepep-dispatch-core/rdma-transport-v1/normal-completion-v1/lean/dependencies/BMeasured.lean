import BLogOrder

/-! The runtime control repeats the same search with one step less
and exactly the successful budget. Neither boundary is an input. -/
namespace Q1.Progress.Native.Joint.Observe
open Routed (recorded)
variable {c e : D} {fuel : Nat}

structure Check where
  journal : Journal
  oneShort : Bool
  sufficient : Bool
  deriving Lean.ToJson

def measure (c : D) (fuel : Nat) : Check :=
  let out := inspect c fuel
  ⟨out,(inspect c (out.cut-1)).reached,(inspect c out.cut).reached⟩

theorem threshold (diff : c ≠ e) (yes : (inspect c fuel).reached = true) (n : Nat) :
    (inspect c n).reached = true ↔ (inspect c fuel).cut ≤ n := by
  obtain ⟨p,z,w,x,y,out⟩ := archivedFork diff
  rw [anchor out,exactCut out yes]

theorem checked (diff : c ≠ e) (yes : (measure c fuel).journal.reached = true) :
    let out := measure c fuel
    let j := out.journal
    out.oneShort = false ∧ out.sufficient = true ∧
    0 < j.cut ∧ j.cut ≤ fuel ∧ Stream.Sorted j.reverseLog ∧ (j.reverseLog.map Prod.fst).Nodup ∧
    ∃ w x y times, ArchivedFork (tape whole.offer j.cut) (whole.state j.cut)
      c e whole w x y ∧ Witnesses c j x times ∧ Journey j whole c x times ∧
      Journey j w c x times ∧ (line (trace c) x.read).requested = some (x.request,x.amount) := by
  obtain ⟨w,x,y,ts,branch,forced,left,right⟩ := certified diff (fuel := fuel) yes
  have pos := branch.atFour
  rw [tape_length] at pos
  have cut : 0 < (inspect c fuel).cut := by omega
  have both := strict c fuel
  have boundary := threshold diff (fuel := fuel) yes
  refine ⟨?_,(boundary _).mpr (Nat.le_refl _),cut,(faithful c fuel).2.1,both.1,both.2,
    w,x,y,ts,branch,forced,left,right,exactAmount branch.paths.tape.1 left⟩
  apply Bool.eq_false_iff.mpr
  intro short
  have missed := (boundary ((inspect c fuel).cut-1)).mp short
  omega

#assert_proof_axioms threshold
#assert_proof_axioms checked
end Q1.Progress.Native.Joint.Observe
