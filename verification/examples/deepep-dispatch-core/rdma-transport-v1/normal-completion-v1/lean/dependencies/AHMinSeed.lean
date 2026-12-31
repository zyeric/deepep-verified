import CreditPrefix

/-! A nonendpoint can be the decisive vote on a real issued payment.
First, a last reader skips four tickets in a single batch. Its report
goes directly from zero to four. No scanner has run at this point. -/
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
def first : List Site :=
  [.start 0 0, .mark 0 0 0, .mark 0 0 0,
   .start 0 1, .mark 0 1 0, .mark 0 1 0,
   .start 0 2, .mark 0 2 0, .mark 0 2 0,
   .start 0 3, .mark 0 3 0, .mark 0 3 0,
   .submit 0 0, .deliver 0 0, .submit 0 0, .deliver 0 0]

def seedSite (i : Nat) := first[i]?.getD (.run 0 7)
def seed : Run input := driveRun .initial fun i => fresh (seedSite i)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2500000 in
theorem starts :
    (seed.state 16).tails 0 0 = 4 ∧
    report seed 0 0 7 28 = 0 ∧ report seed 0 0 7 29 = 4 ∧
    seed.event 0 7 20 = some (.inspect 0 0 0 1) ∧
    seed.event 0 7 27 = some (.skip 0 3) ∧
    seed.event 0 7 28 = some (.batchStore ((input.cfg 0 7).owner.report 0) 4) := by
  decide +kernel

theorem noScan (i : Nat) (lt : i < 29) : seed.site i ≠ .scan 0 := by
  have ht : ∀ j : Fin 29, seedSite j.val ≠ .scan 0 := by decide +kernel
  exact ht ⟨i,lt⟩

theorem unchanged (i : Nat) (le : i ≤ 29) : board seed 0 i = {} := by
  induction i with
  | zero => rfl
  | succ i ih => exact (Extra.scanFrame 0 i (noScan i le)).trans (ih (by omega))

def deferred := Drop.run (seed.reached 29) (.scan 0)

theorem missing : Drop.Missing deferred (.scan 0) := by
  apply Drop.noScan
  change (board seed 0 29).exited = false
  rw [unchanged 29 (Nat.le_refl _)]

theorem frozen (i : Nat) : board deferred 0 i = {} := by
  induction i with
  | zero => exact unchanged _ (Nat.le_refl _)
  | succ i ih => exact (Extra.scanFrame 0 i (missing.absent i)).trans ih

def partSite (i : Nat) :=
  if i < 29 then seedSite i else Drop.order input (.scan 0) (i-29)

def portion : Run input := driveRun .initial fun i => fresh (partSite i)

theorem sameSeed : Same seed portion 29 := by
  refine ⟨rfl,?_⟩
  intro i lt
  change fresh (seedSite i) = fresh (partSite i)
  simp [partSite,lt]

theorem alsoDeferred (i : Nat) : portion.state (29+i) = deferred.state i := by
  induction i with
  | zero => exact (sameSeed.state (Nat.le_refl _)).symm
  | succ i ih =>
    have step : portion.offer (29+i) = deferred.offer i := by
      change fresh (partSite _) = fresh (Drop.order input (.scan 0) i)
      simp [partSite,show ¬29+i < 29 by omega]
    rw [←Nat.add_assoc,portion.next,deferred.next]
    unfold Run.site Run.values
    rw [ih,step]

#assert_proof_axioms starts
#assert_proof_axioms frozen
#assert_proof_axioms alsoDeferred
end Three
end Q1.Progress.CreditBridge.Lift
