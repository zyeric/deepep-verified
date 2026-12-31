import AHPeer
import AHClient

/-! Public client. One run, one completion time, one F2 history at that
time for every channel/destination. Both columns and all rows share it. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

open Extra.Fifo (At Cross)
open ForwardCredit.Pipeline (toJoint toPair)
open ForwardCredit.Joint (takeColumn)
open ForwardCredit (Origin Vote)
variable {n j q token b k : Nat} {w : W} {r : R}


theorem Coupled.result (h : Coupled u c d n t fs) (ok : Reads u d n)
    (done : Complete a (u.cut n)) (s : S) (valid : j < a.total d s)
    (old : q < j) (slot : q % 4 = j % 4) : ∃ i, Landing u c d s n i j q fs := by
  have endAt : (u.state n).ready d s = a.total d s := (done.links d s).1
  have ready : covered (u.state n) d s j := .inl (Nat.lt_of_lt_of_eq valid endAt.symm)
  obtain ⟨i,lt,mark⟩ := markBefore u d s h.init ready
  exact ⟨i,h.authorized ok lt mark old slot⟩

def Achieved (u : Run a) (c d : D) (n : Nat) :=
  ∃ t fs, Coupled u c d n t fs ∧
    (∀ s, ForwardCredit.port (spec a c d s) (t.input s) = column a (u.state n) c d s ∧
      (column a (u.state n) c d s).Safe 4) ∧
    ∀ s j q, j < a.total d s → q < j → q % 4 = j % 4 → ∃ i, Landing u c d s n i j q fs

theorem achieved (init : u.state 0 = World.initial a) (c d : D)
    (done : Complete a (u.cut n)) (ok : Reads u d n) : Achieved u c d n := by
  obtain ⟨t,f,h⟩ := exactPrefix u init c d n ok
  exact ⟨t,f,h,projected h.snapshot (u.sound n) h.path,fun s _ _ => h.result ok done s⟩

theorem samePrefix {l : Launch} (v : Pair.Trace l) (init : v.state 0 = Pair.initial l)
    (fair : v.Fair) : ∃ n, v.Finished n ∧ (∀ c, HistorySafe (v.channel c) n) ∧
      ∀ c d, Reads (v.channel c) d n → Achieved (v.channel c) c d n := by
  obtain ⟨n,done⟩ := v.actualFinish init fair
  exact ⟨n,done,traceSafe v init n,fun c d => achieved (congrFun init c) c d (done.complete c)⟩

theorem client (l : Launch) :
    ∃ n, (Pair.client l).Finished n ∧ (∀ c, HistorySafe ((Pair.client l).channel c) n) ∧
      ∀ c d, Achieved ((Pair.client l).channel c) c d n := by
  obtain ⟨n,done⟩ := (Pair.runLaunch l).2
  exact ⟨n,done,traceSafe _ rfl n,fun c d => achieved rfl c d (done.complete c) (pairReads l c d n)⟩

theorem fifth :
    ∃ n, (Pair.client Trial.five).Finished n ∧
      (∀ c d, Achieved ((Pair.client Trial.five).channel c) c d n) ∧
      ∃ t fs i, let u := (Pair.client Trial.five).channel 0
        Coupled u 0 0 n t fs ∧ Landing u 0 0 0 n i 4 0 fs := by
  obtain ⟨n,done,_,all⟩ := client Trial.five
  obtain ⟨t,fs,h,_,lands⟩ := all 0 0
  obtain ⟨i,paid⟩ := lands 0 4 0 (by change 4 < Trial.input.total 0 0; rw [Trial.geometry.1]; decide)
    (by decide) (by decide)
  exact ⟨n,done,all,t,fs,i,h,paid⟩

#assert_proof_axioms samePrefix
#assert_proof_axioms client
#assert_proof_axioms fifth
#print axioms fifth
end Q1.Progress.CreditBridge.Lift
