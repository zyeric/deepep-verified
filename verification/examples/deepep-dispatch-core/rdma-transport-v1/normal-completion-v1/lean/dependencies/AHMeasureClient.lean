import AHMeasure

/-! Connect measured completion at its own first finishing clock with
B's full accounting and A's native audit. The public selection function
is identical to Pair.choose, with the order shared across attempts. -/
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

namespace Measure
variable {l : Launch} {v' : Pair.Trace l} {β : Type}
  {op : Observe β} {init : β} {x : Sample β}

theorem finishAtClock (v : Pair.Trace l) (cold : v.state 0 = Pair.initial l)
    (fair : v.Fair) (hi : done l (v.state n) = true) : v.Finished n := by
  have goal : ∀ c, Complete (l.slice c) ((v.channel c).cut n) := (doneIff _ _).mp hi
  have stays (j) (le : n ≤ j) : v.state j = v.state n :=
    funext fun c => (v.channel c).stays (goal c) j le
  obtain ⟨m,last⟩ := v.actualFinish cold fair
  have eq : v.state n = v.state m :=
    (stays (max n m) (Nat.le_max_left _ _)).symm.trans
      (last.stays _ (Nat.le_max_right _ _))
  refine ⟨?_,cold ▸ v.replay n,goal,fun c d r => (v.channel c).account (congrFun cold c) d r
    ((goal c).retired d r),?_,?_,?_,stays⟩
  · apply Nat.pos_of_ne_zero
    rintro rfl
    have entered := (goal 0).exited 0
    change ((v.state 0 0).scan 0).exited = true at entered
    rw [cold] at entered
    exact Bool.false_ne_true entered
  · rw [eq]; exact last.drained
  · rw [eq]; exact last.inputs
  rw [eq]; exact last.returned

theorem AsOf.result (ok : AsOf v' op init x) (cold : v'.state 0 = Pair.initial l) (fair : v'.Fair)
    (stop : done l x.world = true) :
    v'.Finished x.clock ∧ (∀ i, i < x.clock → ¬ v'.Finished i) ∧
      (∀ c i, NativeVote.Audit (v'.channel c) c i) ∧
      ∀ c d s j, j < (l.slice c).total d s → 4 ≤ j →
        ∃ i h, NativeVote.CompleteReceipt (v'.channel c) c d s x.clock i j h := by
  rw [ok.1] at stop
  have fin := finishAtClock v' cold fair stop
  refine ⟨fin,?_,fun c => NativeVote.audit _ (congrFun cold c) c,
    fun c _ _ _ lt high => NativeVote.finish (congrFun cold c) (fin.complete c) lt high c⟩
  intro i lt other
  have endAt := (doneIff l (v'.state i)).mpr other.complete
  exact Bool.false_ne_true ((ok.2.2 i lt).symm.trans endAt)

def schedule (l : Launch) :=
  let list := Pair.order l
  fun i : Nat =>
    let k := cycle list (0,.idle) i
    Q1.Progress.Choice.mk k.1 (fresh k.2)

theorem schedule_eq (l : Launch) : schedule l = (Pair.client l).offer := rfl

def run (l : Launch) (op : Observe β) (init : β) (fuel : Nat) :=
  observe l (schedule l) op init fuel

theorem client (l : Launch) (op : Observe β) (init : β) (fuel : Nat) :
    let x := run l op init fuel
    AsOf (Pair.client l) op init x ∧ x.clock ≤ fuel ∧ (done l x.world = false → x.clock = fuel) ∧
      (done l x.world = true → (Pair.client l).Finished x.clock ∧
        (∀ i, i < x.clock → ¬ (Pair.client l).Finished i) ∧
        ∀ c d, let u := (Pair.client l).channel c
          let p := (real l c d).point x.clock
          Completed u c d x.clock p.atCut p.frames ∧
          ∀ s j, j < (l.slice c).total d s → 4 ≤ j →
            ∃ i h, NativeVote.CompleteReceipt u c d s x.clock i j h ∧
              NativeVote.Recognized u c d s i j h p.frames) := by
  intro x
  obtain ⟨ok,limit,stop⟩ := logged (Pair.client l) rfl op init fuel
  refine ⟨ok,limit,stop,?_⟩
  intro yes
  obtain ⟨fin,first,_,all⟩ := ok.result rfl (Pair.runLaunch l).1 yes
  refine ⟨fin,first,?_⟩
  intro c d u p
  refine ⟨p.paired.completed (fin.complete c),?_⟩
  intro s j hi lo
  obtain ⟨i,h,receipt⟩ := all c d s j hi lo
  exact ⟨i,h,receipt,receipt.paid.recognized p.paired receipt.before⟩

#assert_proof_axioms finishAtClock
#assert_proof_axioms AsOf.result
#assert_proof_axioms client
#print axioms client
end Measure
end Q1.Progress.CreditBridge.Lift
