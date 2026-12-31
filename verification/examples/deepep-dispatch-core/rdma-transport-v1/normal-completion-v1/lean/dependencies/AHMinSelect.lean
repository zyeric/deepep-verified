import CreditDecision

/-! Executable start condition for an arbitrary time of the same
original roster. No predetermined iteration count is used in its proof. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

namespace Three
open Trial (five input)
open NativeVote (Receipt CompleteReceipt Row)
variable {baseRun v' : Run input} {origin poll charge : Nat}
def openAt (i : Nat) (x : World) : Bool :=
  decide (29 ≤ i) && (List.finRange 8).all fun r =>
    let p := x.ports 0 r
    !p.retired && p.report 0 == 4 && p.report 1 == 0

theorem opens (i : Nat) (x : World) :
    openAt i x = true ↔ 29 ≤ i ∧ RowsAtFour (x.ports 0) := by
  simp [openAt,RowsAtFour,List.all_eq_true,and_assoc]

theorem fromOpen (h : openAt n (portion.state n) = true) : Start portion n := by
  obtain ⟨lo,rows⟩ := (opens _ _).mp h
  refine ⟨rfl,fun _ _ => World.latestValues _ _ _,lo,?_,?_,?_,rows⟩
  · rw [report,Run.cut,←sameSeed.state (by decide : 28 ≤ 29)]
    exact starts.2.1
  · rw [report,Run.cut,←sameSeed.state (Nat.le_refl _)]
    exact starts.2.2.1
  rw [board,show n = 29 + (n-29) by omega,alsoDeferred]; exact frozen _

theorem drives (h : openAt n (portion.state n) = true) : PassAt (driven n) n := by
  have same : Same portion (driven n) n := by
    refine ⟨rfl,?_⟩
    intro i lt
    change portion.offer _ = plan n i
    rw [plan,ite_eq_left lt]
  refine ⟨(fromOpen h).transfer same,?_,?_,?_⟩
  · intro i lt
    change plan n _ = _
    rw [plan,ite_eq_right (by omega),ite_eq_right (by omega)]
  · change plan n _ = _
    rw [plan,ite_eq_right (by omega),ite_eq_left rfl]
  change plan n _ = _
  rw [plan,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem existsOpen : ∃ n, openAt n (portion.state n) = true := by
  obtain ⟨n,atN⟩ := start
  exact ⟨n,(opens _ _).mpr ⟨atN.edge,atN.reports⟩⟩

theorem stillOpen (good : openAt n (portion.state n) = true) (later : n ≤ j) :
    openAt j (portion.state j) = true := by
  obtain ⟨lo,rows⟩ := (opens _ _).mp good
  have cap : (portion.state j).tails 0 0 = 4 := by
    rw [show j = 29 + (j-29) by omega,alsoDeferred]
    exact tailsAt _
  have x := portion.sound j
  have empty : (portion.state j).tails 0 1 = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans (x.tailBound 0 1) (Nat.le_of_eq Trial.geometry.2.2.1))
  apply (opens _ _).mpr
  refine ⟨by omega,fun r => ?_⟩
  have past : ((portion.state n).ports 0 r).report 0 ≤ ((portion.state j).ports 0 r).report 0 :=
    ((portion.grows later).port 0 r).report 0
  have equal := Nat.le_antisymm (Nat.le_trans ((x.endp 0 r).bound 0) (Nat.le_of_eq cap))
    (Nat.le_trans (Nat.le_of_eq (rows r).2.1.symm) past)
  refine ⟨?_, equal,Nat.eq_zero_of_le_zero (Nat.le_trans ((x.endp 0 r).bound 1) (Nat.le_of_eq empty))⟩
  apply Bool.eq_false_iff.mpr
  intro retired
  have endAt := ((x.project.owners 0 r).ended retired).2.2 0
  exact (by decide : 4 ≠ (5 : Nat)) (equal.symm.trans (endAt.trans Trial.geometry.1))

#assert_proof_axioms drives
#assert_proof_axioms existsOpen
#assert_proof_axioms stillOpen
end Three
end Q1.Progress.CreditBridge.Lift
