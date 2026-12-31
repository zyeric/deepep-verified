import AHGapState
import AHResume

/-! All subsequent states coincide although only one occurrence
sequence ever admits an exact paired replay. Thus exactness cannot
be tested by any predicate of the endpoint world alone. -/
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

namespace Gap
theorem currentLater : FreshAfter (sample 0) 19 := by
  intro i lo
  have step : (sample 0).offer i = fresh (base i) := by
    change choose 0 i = _
    simp [choose,show i ≠ 18 by omega]
  rw [Run.values,step]
  exact World.latestValues _ _ _

theorem good : ∀ i, ReadAt (sample 0) 0 i := by
  apply resume rfl (nextReads (fits _) staleRead) _ currentLater
  apply Together.compatible
  apply together _ _ rfl
  intro i lt _ l k r
  by_cases eq : i = 18
  · subst i
    have clear : ∀ z : L, ∀ t : R, (scanRead ((sample 0).values 18) 0).flag z t = false := by
      set_option maxRecDepth 16000 in decide +kernel
    rw [clear,clear]
  have step : (sample 0).offer i = fresh (base i) := by
    change choose 0 i = _
    simp [choose,eq]
  rw [Run.values,step,fresh,World.latestValues]; rfl

theorem indistinguishable (c : D) (le : 21 ≤ n) :
    (sample 0).state n = (sample 1).state n ∧
    HistorySafe (sample 0) n ∧ HistorySafe (sample 1) n ∧
    Exact (sample 0) c 0 n ∧ ¬Exact (sample 1) c 0 n :=
  ⟨agree n le,safe _ rfl _,safe _ rfl _,exactPrefix _ rfl c _ _ (fun i _ => good i),
    fun h => Nat.not_le_of_lt (by omega) ((impossible.sharp c n).mp h)⟩

theorem noWorldTest (c : D) (le : 21 ≤ n) :
    ¬∃ test : World → Prop, ∀ u : Run input, u.state 0 = World.initial input →
      (test (u.state n) ↔ Exact u c 0 n) := by
  rintro ⟨test,all⟩
  obtain ⟨eq,_,_,yes,no⟩ := indistinguishable c le
  have valid := (all (sample 0) rfl).mpr yes
  rw [eq] at valid
  exact no ((all (sample 1) rfl).mp valid)

#assert_proof_axioms indistinguishable
#assert_proof_axioms noWorldTest
end Gap
end Q1.Progress.CreditBridge.Lift
