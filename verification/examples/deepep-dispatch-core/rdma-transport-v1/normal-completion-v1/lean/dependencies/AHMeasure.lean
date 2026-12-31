import AHCompleteReceipt
import ProgressEvaluate

/-! A measurement adapter for a given original B pair. It uses
B's Evaluate.advance at the selected site and Pair.isolated on the
other side. The result and any folded observations are proved equal
to the very same trace through the returned attempt count. -/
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

abbrev Observe (β : Type) := β → Nat → Q1.Progress.Choice → Pair.State → Pair.State → β

structure Sample (β : Type) where
  clock : Nat
  world : Pair.State
  log : β

def done (l : Launch) (x : Pair.State) : Bool :=
  (Evaluate.Probe.mk 0 (x 0)).done (l.slice 0) && (Evaluate.Probe.mk 0 (x 1)).done (l.slice 1)

theorem doneIff (l : Launch) (x : Pair.State) :
    done l x = true ↔ ∀ c, Complete (l.slice c) ((x c).cut (l.slice c)) := by
  simp only [done,Bool.and_eq_true,Evaluate.Probe.done_iff]
  refine ⟨fun h c => ?_,fun h => ⟨h 0,h 1⟩⟩
  rcases two c with rfl|rfl
  · exact h.1
  exact h.2

/-- Keep the returned table eager. A wrapper returning a function can
be eta-expanded by the execution engine and replay the prefix on
every table lookup. -/
@[noinline] def update (l : Launch) (x : Pair.State) (k : Q1.Progress.Choice) :
    Evaluate.Frozen 2 World :=
  Evaluate.save fun c => if k.channel = c then
      let o := k.atChannel c
      Evaluate.advance (l.slice c) (x c) o.site ((x c).values (l.slice c) o)
    else x c

theorem updated (v : Pair.Trace l) (i) : (update l (v.state i) (v.offer i)).get = v.state (i+1) := by
  rw [update,Evaluate.save_eq]
  funext c
  split
  · let u := v.channel c
    have eq := u.next i
    exact (Evaluate.advance_eq (eq ▸ u.sound (i+1))).trans eq.symm
  · rename_i off
    exact (Pair.isolated (v.step i) c off).symm

def takeOne (l : Launch) (choices : Nat → Q1.Progress.Choice) (op : Observe β)
    (x : Sample β) : Sample β :=
  let k := choices x.clock
  let y := (update l x.world k).get
  ⟨x.clock+1,y,op x.log x.clock k x.world y⟩

def loop (l : Launch) (choices : Nat → Q1.Progress.Choice) (op : Observe β) (x : Sample β) :
    Nat → Sample β
  | 0 => x
  | k+1 => if done l x.world then x else loop l choices op (takeOne l choices op x) k

def observe (l : Launch) (choices : Nat → Q1.Progress.Choice) (op : Observe β) (init : β) (fuel : Nat) :=
  loop l choices op ⟨0,Pair.initial l,init⟩ fuel

def AsOf (v : Pair.Trace l) (op : Observe β) (init : β) (x : Sample β) :=
  x.world = v.state x.clock ∧
  x.log = (List.range x.clock).foldl
    (fun y i => op y i (v.offer i) (v.state i) (v.state (i+1))) init ∧
  ∀ j, j < x.clock → done l (v.state j) = false

variable {op : Observe β} {init : β} {x : Sample β}

theorem AsOf.next (ok : AsOf v' op init x) (active : done l x.world ≠ true) :
    AsOf v' op init (takeOne l v'.offer op x) := by
  obtain ⟨world,log,past⟩ := ok
  rw [world] at active
  simp only [AsOf,takeOne,world,updated,List.range_succ,List.foldl_append,
    List.foldl_cons,List.foldl_nil,log,true_and]
  intro j lt
  by_cases eq : j = x.clock
  · subst j; exact Bool.eq_false_iff.mpr active
  exact past j (by omega)

theorem AsOf.steps (ok : AsOf v' op init x) (fuel : Nat) :
    let y := loop l v'.offer op x fuel
    AsOf v' op init y ∧ x.clock ≤ y.clock ∧ y.clock ≤ x.clock+fuel ∧
      (done l y.world = false → y.clock = x.clock+fuel) := by
  induction fuel generalizing x with
  | zero => exact ⟨ok,Nat.le_refl _,Nat.le_refl _,fun _ => rfl⟩
  | succ k ih =>
    rw [loop]; split
    · rename_i stop
      exact ⟨ok,Nat.le_refl _,Nat.le_add_right _ _,by simp [stop]⟩
    rename_i active
    obtain ⟨next,lo,hi,last⟩ := ih (ok.next active)
    change x.clock+1 ≤ _ at lo
    change _ ≤ x.clock+1+k at hi
    refine ⟨next,by omega,by omega,?_⟩
    intro miss
    exact (last miss).trans (by change x.clock+1+k = _; omega)

theorem logged (v : Pair.Trace l) (start : v.state 0 = Pair.initial l)
    (op : Observe β) (init : β) (fuel : Nat) :
    let y := observe l v.offer op init fuel
    AsOf v op init y ∧ y.clock ≤ fuel ∧ (done l y.world = false → y.clock = fuel) := by
  have beginAt : AsOf v op init ⟨0,Pair.initial l,init⟩ := ⟨start.symm,rfl,by simp⟩
  obtain ⟨seen,_,hi,last⟩ := beginAt.steps fuel
  exact ⟨seen,by simpa [observe] using hi,by simpa [observe] using last⟩

#assert_proof_axioms updated
#assert_proof_axioms logged
end Measure
end Q1.Progress.CreditBridge.Lift
