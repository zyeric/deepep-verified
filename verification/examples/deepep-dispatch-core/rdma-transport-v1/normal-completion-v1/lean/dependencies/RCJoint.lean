import BBranch
import CreditTimeline

/- Independent theorem consumer: the supplied Pair.Trace is retained in every conclusion. -/
namespace RCJoint
open Q1.Progress Q1.Progress.CreditBridge

theorem sameExecution {l : Launch} (v : Pair.Trace l)
    (cold : v.state 0 = Pair.initial l) (fair : v.Fair) :
    Native.Joint.Contract v ∧
    (∀ c n, Lift.Verdict (v.channel c) c n) ∧
    Eventually (fun n => Native.Joint.CompleteHistory v n ∧
      ∀ c d, Lift.Reads (v.channel c) d n ↔
        ∃ t fs, Lift.Completed (v.channel c) c d n t fs) := by
  have b := Native.Joint.contract v cold fair
  refine ⟨b,allCuts v cold,?_⟩
  obtain ⟨n,done⟩ := b.finish
  refine ⟨n,fun i hi => ⟨Native.Joint.completeHistory cold (done i hi),?_⟩⟩
  intro c d
  constructor
  · intro reads
    obtain ⟨t,fs,h⟩ := Lift.exactPrefix (v.channel c) (congrFun cold c) c d i reads
    exact ⟨t,fs,h.completed ((done i hi).done.complete c)⟩
  · rintro ⟨t,fs,h⟩
    exact h.1.reads

def launch : Launch where
  length _ := 10
  cut _ := 5
  mask _ _ _ := 128

theorem eightNonempty : ∀ c d s : D, (launch.slice c).total d s = 5 := by
  intro c d s
  rcases two c with rfl | rfl <;>
    rcases two d with rfl | rfl <;>
    rcases two s with rfl | rfl <;> decide +kernel

theorem sameCompletedClock :
    ∃ n, Native.Joint.CompleteHistory (Pair.client launch) n ∧
      (∀ c, HistorySafe ((Pair.client launch).channel c) n) ∧
      ∀ c d, let h := Lift.real launch c d
        Lift.Completed ((Pair.client launch).channel c) c d n
          (h.point n).atCut (h.point n).frames ∧
        ∀ s, ∃ i, Lift.Timeline ((Pair.client launch).channel c) c d s n i 4 0
          (h.point n).frames := by
  obtain ⟨n,done,all,each⟩ := Lift.onClient launch
  refine ⟨n,Native.Joint.completeHistory rfl (Native.Joint.atEnd rfl done),
    fun c => (all c n).safety,?_⟩
  intro c d h
  have complete := (each c d).2
  refine ⟨complete,?_⟩
  intro s
  obtain ⟨i,land,_⟩ := complete.2.2.2 s 4 0
    (by rw [eightNonempty]; decide) (by decide) (by decide)
  exact ⟨i,land⟩

theorem strictAdvance {l : Launch} (v : Pair.Trace l)
    (cold : v.state 0 = Pair.initial l) (fair : v.Fair)
    (c : D) (n : Nat) (off : ¬ Complete (l.slice c) ((v.channel c).cut n)) :
    ∃ i, n ≤ i ∧ Native.Joint.Advance v c i ∧
      ((v.channel c).cut (i+1) ≠ (v.channel c).cut i) ∧
      Lift.Verdict (v.channel c) c i ∧ Lift.Verdict (v.channel c) c (i+1) := by
  obtain ⟨i,le,_,advance⟩ := (Native.Joint.contract v cold fair).change c n off
  exact ⟨i,le,advance,advance.effective.strict,allCuts v cold c i,allCuts v cold c (i+1)⟩

#assert_proof_axioms sameExecution
#assert_proof_axioms eightNonempty
#assert_proof_axioms sameCompletedClock
#assert_proof_axioms strictAdvance
#print axioms sameExecution
#print axioms sameCompletedClock
end RCJoint
