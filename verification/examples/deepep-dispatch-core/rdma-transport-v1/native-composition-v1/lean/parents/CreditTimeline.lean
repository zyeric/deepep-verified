import AHResume
import AHInvoice

/-! Shared public root for a client with one launch. Supplying a B
trace never requires a second schedule. A current pair has a proved
total stream; for arbitrary pairs the criterion remains explicit. -/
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


def Completed (u : Run a) (c d : D) (n : Nat) (p : P) (fs : List Global) :=
  Coupled u c d n p fs ∧ Complete a (u.cut n) ∧
  (∀ s, ForwardCredit.port (spec a c d s) (p.input s) = column a (u.state n) c d s ∧
    (column a (u.state n) c d s).Safe 4) ∧
  ∀ s j q, j < a.total d s → q < j → q%4 = j%4 →
    ∃ i, Timeline u c d s n i j q fs ∧ ∀ r, Generations u c d s r n i j q fs

theorem Coupled.completed (h : Coupled u c d n t fs) (done : Complete a (u.cut n)) :
    Completed u c d n t fs := by
  exact ⟨h,done,projected h.snapshot (u.sound n) h.path,fun s _ _ => h.allTimelines done s⟩

theorem onPair {l : Launch} (v : Pair.Trace l) (init : v.state 0 = Pair.initial l)
    (fair : v.Fair) :
    (∀ c i, Verdict (v.channel c) c i) ∧
    ∃ n, v.Finished n ∧ ∀ c d, Reads (v.channel c) d n ↔
      ∃ t f, Completed (v.channel c) c d n t f := by
  obtain ⟨n,done⟩ := v.actualFinish init fair
  refine ⟨allCuts v init,n,done,?_⟩
  intro c d
  constructor
  · intro ok
    obtain ⟨t,f,h⟩ := exactPrefix (v.channel c) (congrFun init c) c d n ok
    exact ⟨t,f,h.completed (done.complete c)⟩
  rintro ⟨_,_,h,_⟩
  exact h.reads

theorem onClient (l : Launch) :
    ∃ n, (Pair.client l).Finished n ∧
      (∀ c i, Verdict ((Pair.client l).channel c) c i) ∧
      ∀ c d, let h := real l c d
        (∀ i, Follows (h.point i) (h.point (i+1))) ∧
        Completed ((Pair.client l).channel c) c d n (h.point n).atCut (h.point n).frames := by
  obtain ⟨n,done⟩ := (Pair.runLaunch l).2
  exact ⟨n,done,allCuts _ rfl,fun c d => ⟨(real l c d).follows,
    ((real l c d).point n).paired.completed (done.complete c)⟩⟩

theorem onFifth :
    ∃ n, (Pair.client Trial.five).Finished n ∧
      ∃ i, let u := (Pair.client Trial.five).channel 0
        let p := (real Trial.five 0 0).point n
        Completed u 0 0 n p.atCut p.frames ∧ Timeline u 0 0 0 n i 4 0 p.frames ∧
        (∀ r, Generations u 0 0 0 r n i 4 0 p.frames) := by
  obtain ⟨n,done,_,all⟩ := onClient Trial.five
  have covered := (all 0 0).2
  obtain ⟨i,proof⟩ := covered.2.2.2 0 4 0
    (by change 4 < Trial.input.total 0 0; rw [Trial.geometry.1]; decide) (by decide) (by decide)
  exact ⟨n,done,i,covered,proof⟩

namespace RecordedInput
open Routed (recorded bySource)

theorem onRecorded :
    recorded.source = recorded ∧ driver.Fair ∧
    ∃ n, driver.Finished n ∧ ∀ c d, let p := (real recorded c d).point n
      CoveredAt c d n ∧ Completed (driver.channel c) c d n p.atCut p.frames ∧
      ∀ s, 4 < bySource c d s ∧ ∃ i, Timeline (driver.channel c) c d s n i 4 0 p.frames := by
  obtain ⟨split,fair,n,done,_,cover,_⟩ := consumed
  refine ⟨split,fair,n,done,?_⟩
  intro c d p
  have complete := p.paired.completed (done.complete c)
  refine ⟨cover c d,complete,?_⟩
  intro s
  obtain ⟨count,limit⟩ := Routed.demands c d s
  obtain ⟨i,land,_⟩ := complete.2.2.2 s 4 0 limit (by decide) (by decide)
  exact ⟨Nat.lt_of_lt_of_eq limit count,i,land⟩
end RecordedInput

#assert_proof_axioms onPair
#assert_proof_axioms onClient
#assert_proof_axioms onFifth
#assert_proof_axioms RecordedInput.onRecorded
#print axioms RecordedInput.onRecorded
end Q1.Progress.CreditBridge.Lift
