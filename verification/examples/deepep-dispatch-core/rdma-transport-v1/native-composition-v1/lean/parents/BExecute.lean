import BClient

/-! Reuse the initial package's exact evaluator, with a proof back
to one global alternating trace at a common *global* index. Fuel is an
execution budget only. A false flag implies no negative verdict. -/
namespace Q1.Progress.Native.Joint

theorem completeAt {B : Launch} {v : Pair.Trace B} (cold : v.state 0 = Pair.initial B)
    {n : Nat} (positive : 0 < n) (done : ∀ c, Complete (B.slice c) ((v.channel c).cut n)) :
    CompleteHistory v n := by
  have fair : v.Fair := fun c => fairAfter (done c)
  have stable (j) (le : n ≤ j) : v.state j = v.state n :=
    funext fun c => (v.channel c).stays (done c) j le
  obtain ⟨k,after⟩ := sustained v cold fair
  have finish := after (max n k) (Nat.le_max_right _ _)
  have eq := stable (max n k) (Nat.le_max_left _ _)
  apply completeHistory cold
  apply atEnd cold
  refine ⟨positive,allChannels v cold n,done,fun c d r =>
    (v.channel c).account (coldChannel v cold c) d r ((done c).retired d r),?_,?_,?_,stable⟩
  · rw [← eq]; exact finish.drained
  · rw [← eq]; exact finish.inputs
  · rw [← eq]; exact finish.returned

namespace Execute
open Evaluate (Result evaluate probe probe_eq)
variable {B : Launch}

def localRuns (B : Launch) : LocalRuns B := fun c =>
  roundRun (show World.Reach (B.slice c) (World.initial (B.slice c)) from .initial)

def actual (B : Launch) : Pair.Trace B := interleave (localRuns B)

theorem started (B : Launch) : Started (localRuns B) := fun _ => rfl

theorem fair (B : Launch) : (actual B).Fair :=
  (alternatingFair (started B)).mpr (fun c => singleFair (B.slice c) [])

theorem all (B : Launch) : Contract (actual B) ∧ Eventually (CompleteHistory (actual B)) :=
  ((combined (actual B) rfl).2.2 (fair B))

structure Sample where
  first : Result
  second : Result
  horizon : Nat
  complete : Bool
  deriving Lean.ToJson

def run (label : String) (B : Launch) (fuel : Nat) : Sample :=
  let x := evaluate label B 0 fuel
  let y := evaluate label B 1 fuel
  ⟨x,y,max 1 (max (2*x.attempts-1) (2*y.attempts)),x.complete && y.complete⟩

theorem fromFlag {label : String} {fuel n : Nat} {c : D}
    (ok : (evaluate label B c fuel).complete = true)
    (enough : (evaluate label B c fuel).attempts ≤ localIndex c n) :
    Complete (B.slice c) (((actual B).channel c).cut n) := by
  let a := B.slice c
  let p := probe a (World.initial a) fuel
  let u := localRuns B c
  have yes : Complete a (p.world.cut a) := (p.done_iff a).mp ok
  have eq : p.world = u.state p.attempts := (probe_eq (a := a) .initial fuel).2.1
  have localDone : Complete a (u.cut p.attempts) := by
    rw [Run.cut,← eq]; exact yes
  have time : ((actual B).channel c).state n = u.state (localIndex c n) :=
    (alternating (started B) c).clock n
  rw [Run.cut,time,u.stays localDone _ enough]
  exact localDone

theorem honest {label : String} {fuel : Nat} (ok : (run label B fuel).complete = true) :
    CompleteHistory (actual B) (run label B fuel).horizon := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp
    (show ((evaluate label B 0 fuel).complete && (evaluate label B 1 fuel).complete) = true from ok)
  apply completeAt (v := actual B) rfl (by unfold run; dsimp only; omega)
  intro c
  rcases two c with eq|eq
  · subst c; apply fromFlag left; simp only [run,localIndex,Fin.val_zero]; omega
  · subst c; apply fromFlag right; simp only [run,localIndex,Fin.val_one]; omega

theorem archived {fuel : Nat} (ok : (run "Q1" Routed.recorded fuel).complete = true) :
    Recorded (actual Routed.recorded) (run "Q1" Routed.recorded fuel).horizon :=
  recordedEnd (honest ok).toEnd

#assert_proof_axioms completeAt
#assert_proof_axioms started
#assert_proof_axioms fair
#assert_proof_axioms all
#assert_proof_axioms fromFlag
#assert_proof_axioms honest
#assert_proof_axioms archived
end Execute
end Q1.Progress.Native.Joint
