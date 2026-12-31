import DNegativeCurrent
import DProjection

/-! The identical-tables counterexample reaches the actual exported
channel interface. Its first stop is forced to be 1 versus 2 even
though both controls are fresh and the original key table is equal. -/
namespace Q1.Progress.Output.DispatchNegative.Now
open Tapes (twin left firstL)
open _root_.Q1.Progress.Output.Dispatch (Provided)
set_option maxRecDepth 32768
set_option maxHeartbeats 1900000
variable {n : Nat} {v : Pair.Trace twin}

abbrev a := (DLayout.seed twin).bytes 0
abbrev produce (v : Pair.Trace twin) (n : Nat) :=
  Q1.Progress.Evening.Provider v n → Output.Evening.Reads v n 0 → Provided v n a

theorem small : Output.Evening.Fits twin 0 := Dispatch.enough (by decide +kernel) 0

theorem inputs (h : Exact v n) : Q1.Progress.Evening.Provider v n :=
  Q1.Progress.Evening.provideCurrent h.cut.cold (fun c i _ => h.current.1 c i)

theorem earlyStop (le : 32 ≤ n) (q : Provided left n a) :
    (q.plan.q 0 0).stop 0 = 1 := by
  rw [Dispatch.Provided.stops q 0 0 19 0 (by omega) crossedLeft.1]
  have below := crossedLeft.1.2
  have above := Nat.le_trans (takenMono (left.channel 0) 0 0 20 31 (by decide))
    crossedLeft.2.2.1.1
  exact Nat.le_antisymm above below

theorem lateStop (le : 32 ≤ n) (done : Exact together n) (q : Provided together n a) :
    (q.plan.q 0 0).stop 0 = 2 := by
  rw [Dispatch.Provided.stops q 0 0 31 0 le crossedTogether.1]
  have full : taken (together.channel 0) 0 0 n = 2 :=
    ((done.cut.done.complete 0).windows 0 0).2.1.trans
      (show (twin.slice 0).rows 0 0 = 2 by decide +kernel)
  exact Nat.le_antisymm (Nat.le_trans (takenMono _ _ _ _ _ le) (Nat.le_of_eq full))
    crossedTogether.2.2.1.2

def Distinguishes (x : Provided left n a) (y : Provided together n a) :=
  (x.plan.q 0 0).stop 0 = 1 ∧ (y.plan.q 0 0).stop 0 = 2 ∧
  (x.plan.q 0 0).stop ≠ (y.plan.q 0 0).stop

theorem forced (le : 32 ≤ n) (done : Exact together n)
    (x : Provided left n a) (y : Provided together n a) : Distinguishes x y := by
  have u := earlyStop le x
  have w := lateStop le done y
  exact ⟨u,w,fun eq => (show (1 : Nat) ≠ 2 by decide) (u.symm.trans ((congrFun eq 0).trans w))⟩

theorem customer (make : ∀ {w : Pair.Trace twin} {k : Nat}, w.Finished k → produce w k) :
    ∃ n, Exact left n ∧ Exact together n ∧ table left n = table together n ∧
      ∃ (x : Provided left n a) (y : Provided together n a), Distinguishes x y := by
  obtain ⟨n,le,x,y,eq,_⟩ := exactPair
  exact ⟨n,x,y,eq,make x.cut.done (inputs x) (Dispatch.compatible (inputs x) 0),
    make y.cut.done (inputs y) (Dispatch.compatible (inputs y) 0),forced le y _ _⟩

#assert_proof_axioms small
#assert_proof_axioms inputs
#assert_proof_axioms forced
#assert_proof_axioms customer
#print axioms customer
end Q1.Progress.Output.DispatchNegative.Now
