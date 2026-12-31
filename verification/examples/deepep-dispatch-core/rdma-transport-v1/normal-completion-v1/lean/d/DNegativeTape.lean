import O1Collision
import DNegativeEmpty

/-! Change only the two receive-side attempts between the two publishes.
The merged items, including the copy clocks, stay fixed. -/
namespace Q1.Progress.Output.DispatchNegative
open Tapes (twin left firstL lastL)
open Extra.Fifo (Cross once)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def delayed := ((Tapes.tape 0 1).set 18 ⟨0,fresh .idle⟩).set 19 ⟨0,fresh .idle⟩
def together := Native.extend twin delayed

theorem offers : (left.channel 0).site 18 = .receive 0 0 ∧
    (left.channel 0).site 19 = .finishRead 0 0 ∧
    (together.channel 0).site 18 = .idle ∧ (together.channel 0).site 19 = .idle ∧
    (left.channel 0).site 30 = .receive 0 0 ∧ (left.channel 0).site 31 = .finishRead 0 0 ∧
    (together.channel 0).site 30 = .receive 0 0 ∧
    (together.channel 0).site 31 = .finishRead 0 0 := by
  decide +kernel

theorem crossedLeft :
    Cross (taken (left.channel 0) 0 0) 19 0 ∧ pending (left.channel 0) 0 0 18 = none ∧
    Cross (taken (left.channel 0) 0 0) 31 1 ∧ pending (left.channel 0) 0 0 30 = none ∧
    Cross (posted (left.channel 0) 0 0) 17 0 ∧ Cross (posted (left.channel 0) 0 0) 29 1 := by
  unfold Cross
  decide +kernel

theorem crossedTogether :
    Cross (taken (together.channel 0) 0 0) 31 0 ∧ pending (together.channel 0) 0 0 30 = none ∧
    Cross (taken (together.channel 0) 0 0) 31 1 ∧
    Cross (posted (together.channel 0) 0 0) 17 0 ∧ Cross (posted (together.channel 0) 0 0) 29 1 := by
  unfold Cross
  decide +kernel

theorem combined : Actual together 0 0 32 firstL ∧ Actual together 0 0 32 lastL := by
  have a : Copy (together.channel 0) 0 0 0 0 0 14 := by constructor <;> decide +kernel
  have b : Copy (together.channel 0) 0 0 1 0 1 25 := by constructor <;> decide +kernel
  exact ⟨⟨Tapes.actual.1.member,Tapes.actual.1.locate,a,crossedTogether.1.2⟩,
    ⟨Tapes.actual.2.2.1.member,Tapes.actual.2.2.1.locate,b,crossedTogether.2.2.1.2⟩⟩

/-- Identical item at cut 32 does not imply identical visibility at cut 20. -/
theorem earlierDifference :
    recover left 0 0 20 firstL.point = some firstL ∧
    recover together 0 0 20 firstL.point = none := by
  refine ⟨readItem rfl ⟨Tapes.actual.1.member,Tapes.actual.1.locate,Tapes.actual.1.action,
    crossedLeft.1.2⟩,missing rfl ?_⟩
  exact Nat.not_lt_of_ge (Nat.le_trans (takenMono (together.channel 0) 0 0 20 31
    (by decide)) crossedTogether.1.1)

theorem classify {v : Pair.Trace twin} {n : Nat}
    (x : Actual v 0 0 n firstL) (y : Actual v 0 0 n lastL)
    (d : D) (r : R) (e : Item) :
    Actual v d r n e ↔ d = 0 ∧ r = 0 ∧ (e = firstL ∨ e = lastL) := by
  constructor
  · intro h
    have flags : ∀ d : D, ∀ r : R,
        (twin.mask 0 d 0).val.testBit r.val = true → d = 0 ∧ r = 0 := by decide +kernel
    have ht : (e.key twin).2 < 1 := h.eligible.1
    have token : (e.key twin).2 = 0 := by omega
    obtain ⟨rfl,rfl⟩ := flags d r h.eligible.2
    refine ⟨rfl,rfl,?_⟩
    rcases two (e.key twin).1 with s | s
    · exact Or.inl (h.byKey x (Prod.ext s token))
    · exact Or.inr (h.byKey y (Prod.ext s token))
  · rintro ⟨rfl,rfl,rfl | rfl⟩
    · exact x
    · exact y

def table (v : Pair.Trace twin) (n : Nat) : D → R → Point → Option Item :=
  fun d r => recover v d r n

theorem sameActual {n : Nat} (le : 32 ≤ n) (d : D) (r : R) (e : Item) :
    Actual left d r n e ↔ Actual together d r n e :=
  (classify (survives Tapes.actual.1 le) (survives Tapes.actual.2.2.1 le) d r e).trans
    (classify (survives combined.1 le) (survives combined.2 le) d r e).symm

theorem sameTable {n : Nat} (le : 32 ≤ n) : table left n = table together n := by
  funext d r p
  change recover left d r n p = recover together d r n p
  have same (e : Item) : recover left d r n p = some e ↔ recover together d r n p = some e := by
    rw [recover_iff (v := left) rfl,recover_iff (v := together) rfl,sameActual le]
  cases l : recover left d r n p with
  | some e => exact ((same e).mp l).symm
  | none =>
    cases z : recover together d r n p with
    | none => rfl
    | some e => exact l.symm.trans ((same e).mpr z)

#assert_proof_axioms offers
#assert_proof_axioms crossedLeft
#assert_proof_axioms crossedTogether
#assert_proof_axioms combined
#assert_proof_axioms earlierDifference
#assert_proof_axioms classify
#assert_proof_axioms sameActual
#assert_proof_axioms sameTable
#print axioms offers
#print axioms crossedLeft
#print axioms crossedTogether
#print axioms combined
#print axioms earlierDifference
#print axioms classify
#print axioms sameActual
#print axioms sameTable
end Q1.Progress.Output.DispatchNegative
