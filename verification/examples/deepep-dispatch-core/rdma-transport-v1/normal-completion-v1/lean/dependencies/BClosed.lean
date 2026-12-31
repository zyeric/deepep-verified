import BProjection

/-! At a complete cut no actual request or live scanner remains.
Exactness up to any one such cut suffices for the original infinite run,
even when arbitrary sample vectors and arbitrary later sites are offered. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
variable {B : Launch} {v : Pair.Trace B} {c d : D} {i n : Nat}

theorem afterDone {a : Input} {u : Run a} (done : Complete a (u.cut n))
    (le : n ≤ i) (d : D) : Lift.ReadAt u d i := by
  have finished : Complete a (u.cut i) := by rw [Run.cut,u.stays done i le]; exact done
  have no := Extra.noRead (u.sound i) finished
  constructor
  · intro s w req
    obtain ⟨_,_,sample⟩ := sameRequest.mp req
    have asked := sample.asked
    rw [no] at asked
    contradiction
  · intro s r req
    rw [no] at req
    contradiction
  · intro _ live
    exact (Bool.false_ne_true (live.symm.trans (finished.exited d))).elim

theorem wholeChannel {a : Input} {u : Run a} (done : Complete a (u.cut n))
    (old : Lift.Reads u d n) (i : Nat) : Lift.ReadAt u d i := by
  by_cases early : i < n
  · exact old i early
  · exact afterDone done (Nat.le_of_not_gt early) d

theorem entire (done : End v n) (old : Reads v n) : Admissible v :=
  fun c d => wholeChannel (done.done.complete c) (old c d)

def Completed (v : Pair.Trace B) (l : Lines v) (n : Nat) :=
  CompleteHistory v n ∧ ∀ c d, let p := (l.line c d).point n
    Lift.Completed (v.channel c) c d n p.atCut p.frames

theorem Lines.completed (l : Lines v) (cold : v.state 0 = Pair.initial B) (done : End v n) :
    Completed v l n :=
  ⟨completeHistory cold done,fun c d =>
    ((l.line c d).point n).paired.completed (done.done.complete c)⟩

theorem Lines.persistent (l : Lines v) (cold : v.state 0 = Pair.initial B) (done : End v n)
    (i) (le : n ≤ i) : Completed v l i :=
  l.completed cold (atEnd cold (persists v cold done.done le))

theorem Lines.changes (l : Lines v) (h : Advance v c i) :
    Lift.LocalJoin (v.channel c) i ∨
      ∃ d, ∀ n, i < n → Lift.Recorded (v.channel c) c d i ((l.line c d).point n).frames := by
  rcases Lift.activity h.effective.strict with ⟨d,s,b,seen⟩|join
  · exact .inr ⟨d,fun n lt => ((l.line c d).point n).paired.record lt seen⟩
  · exact .inl join

theorem Lines.witness (l : Lines v) (cold : v.state 0 = Pair.initial B) (fair : v.Fair) :
    Contract v ∧ Eventually (Completed v l) ∧ ∀ n, Endpoint.Accepts v n := by
  have safe := contract v cold fair
  obtain ⟨k,h⟩ := safe.finish
  exact ⟨safe,⟨k,fun n hi => l.completed cold (h n hi)⟩,fun n => backed
    (fun c d i _ => l.accepted c d i)⟩

theorem terminalIff (cold : v.state 0 = Pair.initial B) :
    (∃ n, End v n ∧ Exact v n) ↔
      v.Fair ∧ ∃ l : Lines v, Eventually (Completed v l) := by
  constructor
  · rintro ⟨n,done,paired⟩
    have fair : v.Fair := fun c => fairAfter (done.done.complete c)
    let l := paths cold (entire done ((exactIff cold n).mp paired))
    exact ⟨fair,l,(l.witness cold fair).2.1⟩
  · rintro ⟨_,l,n,late⟩
    exact ⟨n,(late n (Nat.le_refl _)).1.toEnd,(linesIff cold).mp ⟨l⟩ n⟩

theorem atAnyEnd (cold : v.state 0 = Pair.initial B) (done : End v n) :
    Exact v n ↔ Nonempty (Lines v) :=
  ⟨fun h => (existsLines cold).mpr (entire done ((exactIff cold n).mp h)),
    fun h => (linesIff cold).mp h n⟩

#assert_proof_axioms afterDone
#assert_proof_axioms wholeChannel
#assert_proof_axioms entire
#assert_proof_axioms Lines.completed
#assert_proof_axioms Lines.persistent
#assert_proof_axioms Lines.changes
#assert_proof_axioms Lines.witness
#assert_proof_axioms terminalIff
#assert_proof_axioms atAnyEnd
end Q1.Progress.Native.Joint.Mapping
