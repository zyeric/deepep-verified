import AHSweep
import AHSplitLast

/-! The empty trace already separates three distinct prefix conditions.
The first stale flag is the last chance for a current-only suffix,
whereas a later zero can still be legal. All cutoffs concern this one
fixed attempt sequence. -/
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

namespace SplitVote
open Recovery (ReadyAt Possible)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem firstFlag :
    (board run 0 9).exited = false ∧
    (board run 0 9).sample (activeLane 0) = none ∧
    ((board run 0 9).flags.map (fun f => f (activeLane 0))) = some true ∧
    ((board run 0 9).flags.map (fun f => f 30)) = some false ∧
    ∀ r, ((run.state 9).ports 0 r).retired = true := by
  decide +kernel

theorem firstLoss : ¬ReadyAt run 0 9 := by
  obtain ⟨live,blank,yes,no,done⟩ := firstFlag
  rintro ((stop|ok)|⟨r,_,active⟩)
  · contradiction
  · obtain ⟨f,held,on⟩ := Option.map_eq_some_iff.mp yes
    have bad := (ok 0 blank (by
      intro g same
      obtain rfl := Option.some.inj (same.symm.trans held); exact on) 30).2 f held
    simp [held,bad] at no
  exact Bool.false_ne_true (active.symm.trans (done r))

theorem onlyMixed (i) (other : i ≠ 8) : run.values i = current (run.cut i) := by
  funext word lane
  apply World.latestLane
  change (choose i).sample lane = none
  unfold choose
  split
  · rfl
  simp [other]

theorem cutoff (n : Nat) : (Reads run 0 n ∧ ReadyAt run 0 n) ↔ n ≤ 8 := by
  constructor
  · rintro ⟨past,ok⟩
    by_cases le : n ≤ 8
    · exact le
    exact (firstLoss (Recovery.freshNecessary (u := run) rfl (by omega : 9 ≤ n) past
      (fun i hi => onlyMixed i (by omega)) ok)).elim
  intro limit
  have fresh : ∀ i, i < n → run.values i = current (run.cut i) :=
    fun i hi => onlyMixed i (by omega)
  exact ⟨latest _ _ rfl fresh,.inl (.inr (Together.compatible
    (together run 0 rfl (fun i hi _ _ _ _ => by rw [fresh i hi]; rfl))))⟩

theorem patchLimit (n : Nat) : Possible run 0 n ↔ n ≤ 22 := by
  constructor
  · rintro ⟨past,ok⟩
    by_cases le : n ≤ 22
    · exact le
    exact (doomed (Recovery.necessary (u := run) rfl (by omega : 23 ≤ n) past ok)).elim
  intro le
  exact ⟨fun i hi => fits i (by omega),
    Recovery.necessary (u := run) rfl le salvageable.1.1 salvageable.1.2⟩

theorem three (n : Nat) :
    ((Reads run 0 n ∧ ReadyAt run 0 n) ↔ n ≤ 8) ∧
    (Possible run 0 n ↔ n ≤ 22) ∧ (Exact run c 0 n ↔ n ≤ 24) :=
  ⟨cutoff n,patchLimit n,impossible.sharp c n⟩

#assert_proof_axioms firstLoss
#assert_proof_axioms three
end SplitVote
end Q1.Progress.CreditBridge.Lift
