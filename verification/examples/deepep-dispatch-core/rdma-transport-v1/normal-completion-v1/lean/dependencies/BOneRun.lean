import BAllStamped
import BSplitPair

/-! Public entry point. Safety, actual progress and the sharper projection
use the same Pair clock. Requirements for exact F2 histories stay visible. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
open Potential (Costed Extent changes budget weight)
variable {B : Launch} {v : Pair.Trace B} {p : List Choice} {z : Pair.State}

structure Cut (B : Launch) (p : List Choice) (z : Pair.State) : Prop where
  native : PrefixResult B p z
  projection : Projected B p z
  completes : ∃ w m, Costed B p z w m
  exact : CanFinish B p z ↔ Restorable B p z
  fixed : Restorable B p z ↔ ∃ w m, FixedCompletion B p z w m
  now : ReadyToResume z → (CanFinish B p z ↔ Fits B p)
  orders : Fits B p → ReadyToResume z → ∀ c e, c ≠ e →
    ∃ w k m, Serial B p z c e w k ∧ FixedCompletion B p z w m
  stamps : ∀ c d s j, 4 ≤ j → CreditBridge.covered (z c) d s j →
    ∃ x, ∀ v : Pair.Trace B, Realizes v p →
      ∀ i, p.length ≤ i → ∀ q, q < j → q%4 = j%4 →
      ∀ t f, Lift.Coupled (v.channel c) c d i t f →
        Aligned B c (v.channel c) d s i j q x f

theorem atReplay (ran : Global B p z) : Cut B p z := by
  obtain ⟨native,existsCost,_⟩ := Potential.finite ran
  refine ⟨native,stored ran,existsCost,criterion ran,fixedIff ran,iffReady ran,?_,?_⟩
  · intro fits ready c e diff
    obtain ⟨w,k,s,l,_,m,cost⟩ := either ran fits ready diff
    exact ⟨w,k,m,s,fixedCompletion cost l.accepted⟩
  · intro c d s j big cover
    obtain ⟨x,always⟩ := native.stamps c d s j big cover
    exact ⟨x,fun v h i le _ lt slot _ _ path =>
      align ((always v h).1 i le) path lt slot⟩

structure Result (v : Pair.Trace B) : Prop where
  cold : v.state 0 = Pair.initial B
  safe : ∀ n, AtTime v n ∧ Cut B (tape v.offer n) (v.state n) ∧ Realizes v (tape v.offer n)
  mapped : ∀ c n, Lift.Verdict (v.channel c) c n
  condition : ∀ n, Exact v n ↔ Reads v n
  coherent : Nonempty (Lines v) ↔ ∀ n, Exact v n
  charge : ∀ t n, weight B (v.state t) + (changes v t n).length ≤ budget B
  support : ∃ n, Extent v n
  iffFair : v.Fair ↔ Contract v
  fair : v.Fair → Eventually (CompleteHistory v) ∧
    (∀ t, ∃ m, Costed B (tape v.offer t) (v.state t) v m) ∧
    (∀ l : Lines v, Eventually (Settled v l)) ∧
    (Admissible v → ∀ t, ∃ m, FixedCompletion B (tape v.offer t) (v.state t) v m)
  terminal : (∃ n, End v n ∧ Exact v n) ↔ v.Fair ∧ ∃ l : Lines v, Eventually (Settled v l)

theorem oneRun (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Result v := by
  obtain ⟨each,bound,extent,fair⟩ := wholeRun v cold
  refine ⟨cold,fun i => ⟨(each i).1,atReplay (each i).1.exactPrefix,(each i).2.2.1⟩,
    allCuts v cold,exactIff cold,linesIff cold,bound,extent,(exactContract cold).1,?_,atTerminal cold⟩
  intro h
  obtain ⟨_,done,costs⟩ := fair h
  refine ⟨done,costs,fun l => forever cold l h,?_⟩
  intro ok t
  obtain ⟨m,cost⟩ := costs t
  exact ⟨m,fixedCompletion cost ok⟩

#assert_proof_axioms atReplay
#assert_proof_axioms oneRun
end Q1.Progress.Native.Joint.Mapping
