import AHMinSelect

/-! Find the first admissible switching point by executing B's own
evaluator. The returned clock is absolute. Exhaustion is explicit. -/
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
def seek (x : World) (i : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 => if openAt i x then some i else
      seek (Evaluate.advance input x (partSite i) (current (x.cut input))) (i+1) fuel

theorem single (i : Nat) :
    Evaluate.advance input (portion.state i) (partSite i) (current ((portion.state i).cut input)) =
      portion.state (i+1) := by
  have eq := portion.next i
  have vals : portion.values i = current ((portion.state i).cut input) :=
    World.latestValues _ _ _
  rw [vals] at eq
  exact (Evaluate.advance_eq (eq ▸ portion.sound (i+1))).trans eq.symm

theorem seekIff (i stop fuel : Nat) :
    seek (portion.state i) i fuel = some stop ↔
      i ≤ stop ∧ stop < i+fuel ∧ openAt stop (portion.state stop) = true ∧
        ∀ k, i ≤ k → k < stop → openAt k (portion.state k) = false := by
  induction fuel generalizing i with
  | zero => rw [seek]; constructor
            · intro eq; contradiction
            rintro ⟨lo,hi,_⟩; omega
  | succ fuel ih =>
    rw [seek]; split
    · rename_i good
      constructor
      · intro eq; cases eq
        exact ⟨Nat.le_refl _,by omega,good,fun _ lo hi => False.elim (by omega)⟩
      rintro ⟨lo,_,_,first⟩
      obtain rfl : i = stop := Nat.le_antisymm lo (Nat.le_of_not_gt (fun lt =>
        Bool.false_ne_true ((first i (Nat.le_refl _) lt).symm.trans good)))
      rfl
    rename_i miss
    rw [single,ih]
    constructor
    · rintro ⟨lo,hi,good,first⟩
      refine ⟨by omega,by omega,good,?_⟩
      intro k bound lt
      by_cases eq : i = k
      · subst k; exact Bool.eq_false_iff.mpr miss
      exact first _ (by omega) lt
    rintro ⟨lo,hi,good,first⟩
    have ne : i ≠ stop := by rintro rfl; exact miss good
    exact ⟨by omega,by omega,good,fun _ l => first _ (by omega)⟩

def findFirst (fuel : Nat) := seek (World.initial input) 0 fuel

theorem found (q : findFirst k = some n) :
    n < k ∧ PassAt (driven n) n ∧
    (∀ i, openAt i (portion.state i) = true ↔ n ≤ i) ∧
    (∀ fuel, findFirst fuel = some n ↔ n < fuel) := by
  obtain ⟨lo,hi,good,first⟩ := (seekIff 0 n k).mp q
  rw [Nat.zero_add] at hi
  refine ⟨hi,drives good,fun i => ⟨?_,stillOpen good⟩,fun fuel => ?_⟩
  · intro ok
    exact Nat.le_of_not_gt fun lt => Bool.false_ne_true ((first i (Nat.zero_le _) lt).symm.trans ok)
  exact ⟨fun h => by simpa using ((seekIff 0 n fuel).mp h).2.1,fun lt =>
    (seekIff 0 n fuel).mpr ⟨lo,by simpa using lt,good,first⟩⟩

theorem eventuallyFound : ∃ k n, findFirst k = some n := by
  obtain ⟨n,good⟩ := existsOpen
  have least (m : Nat) (yes : openAt m (portion.state m) = true) :
      ∃ i, i ≤ m ∧ openAt i (portion.state i) = true ∧
        ∀ j, j < i → openAt j (portion.state j) = false := by
    induction m with
    | zero => exact ⟨0,Nat.le_refl _,yes,fun _ lt => False.elim (by omega)⟩
    | succ m ih =>
      by_cases prev : openAt m (portion.state m) = true
      · obtain ⟨i,le,ready,early⟩ := ih prev
        exact ⟨i,by omega,ready,early⟩
      exact ⟨_,Nat.le_refl _,yes,fun _ lt => Bool.eq_false_iff.mpr (fun h => prev (stillOpen h (by omega)))⟩
  obtain ⟨i,le,ready,early⟩ := least n good
  exact ⟨n+1,i,(seekIff 0 i (n+1)).mpr ⟨Nat.zero_le _,by omega,ready,fun j _ => early j⟩⟩

#assert_proof_axioms found
#assert_proof_axioms eventuallyFound
#print axioms found
end Three
end Q1.Progress.CreditBridge.Lift
