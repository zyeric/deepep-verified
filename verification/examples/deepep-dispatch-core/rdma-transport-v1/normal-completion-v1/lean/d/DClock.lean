import RCExportJoint
import VGlobal
import O1NativeReplay
import O1InverseMerge

/-! Keep the caller's Pair.Trace. The four streams, when they exist, are
chosen once. A row's installation is identified by its original transition,
including on a run with no exact interpretation. -/
namespace Q1.Progress.Output.Dispatch
open CreditBridge CreditBridge.Lift
variable {B : Launch} {v : Pair.Trace B} {c d : D} {s : S} {r : R}
    {n k : Nat} {e : Item} {x : Clocks}

def Endpoints (v : Pair.Trace B) := ∀ c d i, ReadAt (v.channel c) d i
abbrev Streams (v : Pair.Trace B) := ∀ c d, Stream (v.channel c) c d

theorem streams_iff (cold : v.state 0 = Pair.initial B) (fair : v.Fair) :
    Nonempty (Streams v) ↔ Endpoints v := by
  have h := (Viability.fixed cold fair (fun _ _ => true)).2
  constructor
  · rintro ⟨tr⟩ c d
    exact h.mp (fun i j _ => ⟨tr i j⟩) c d rfl
  · intro reads
    exact ⟨fun c d => Classical.choice (h.mpr (fun i j _ => reads i j) c d rfl)⟩

theorem turns (cold : v.state 0 = Pair.initial B) (seq : All.UsesTurns v) :
    Endpoints v := by
  intro c d i
  refine Lift.latest (v.channel c) d (n := i+1) (congrFun cold c) ?_ i (Nat.lt_succ_self _)
  intro j _
  funext w l
  apply World.latestLane
  change ((v.channel c).offer j).sample l = none
  rw [seq c,All.cycle_eq]
  split <;> rfl

/-- With the *specified* execution retained, history viability at every
cut is equivalent to exact reads at every actual step. No extension is
used in the backward direction. -/
theorem allCuts_iff (cold : v.state 0 = Pair.initial B) (fair : v.Fair) :
    (∀ k, Viability.PairTest .history v (fun _ _ => true) k) ↔ Endpoints v := by
  constructor
  · exact fun all c d i => (all (i+1) c d rfl).1 i (Nat.lt_succ_self _)
  · intro ok k c d _
    obtain ⟨n,h⟩ := (Viability.fixed cold fair (fun _ _ => true)).1
    exact Viability.necessary (congrFun cold c) ⟨rfl,fun _ _ => rfl⟩
      (fun bad => by contradiction) (Nat.le_max_left k n)
      ((h _ (Nat.le_max_right k n)).complete c) (fun i _ => ok c d i)

structure Cut (v : Pair.Trace B) (n : Nat) : Prop where
  cold : v.state 0 = Pair.initial B
  done : v.Finished n
  history : Native.Joint.CompleteHistory v n
  mapping : Native.Joint.Mapping.Result v
  certified : ∀ c i, Certified B c (Tape (v.channel c) i) (v.state i c)
  rows : ∀ d r, Result v d r n

theorem atCut (cold : v.state 0 = Pair.initial B) (done : v.Finished n) : Cut v n :=
  ⟨cold,done,Native.Joint.completeHistory cold (Native.Joint.atEnd cold done),
    Native.Joint.Mapping.oneRun v cold,Certified.onTrace v cold,terminal cold done⟩

def Fixed (v : Pair.Trace B) (n : Nat) :=
  ∀ c d s j, j < (B.slice c).total d s → 4 ≤ j →
    ∃ i h, NativeVote.CompleteReceipt (v.channel c) c d s n i j h ∧
      (∀ m, i < m → Stable B c d s (Tape (v.channel c) m) i j h) ∧
      (Reads (v.channel c) d n ↔ ∃ t f, Completed (v.channel c) c d n t f ∧
        NativeVote.Recognized (v.channel c) c d s i j h f)

theorem common (cold : v.state 0 = Pair.initial B) (fair : v.Fair) :
    ∃ n, Cut v n ∧ Fixed v n := by
  obtain ⟨mapping,certified,n,history,done,fixed⟩ := RCExportJoint.sameExecution v cold fair
  exact ⟨n,⟨cold,done,history,mapping,certified,terminal cold done⟩,fixed⟩

structure Bill (v : Pair.Trace B) (d : D) (n : Nat) (e : Item) (x : Clocks)
    (h : NativeVote.Index) : Prop where
  paid : NativeVote.CompleteReceipt (v.channel e.point.channel) e.point.channel d e.source
    n x.mark e.ticket h
  sameToken : h.token = e.token
  samePack : h.pack = x.pack
  stable : ∀ m, x.mark < m → Stable B e.point.channel d e.source
    (Tape (v.channel e.point.channel) m) x.mark e.ticket h
  recognized : ∀ tr : Streams v, NativeVote.Recognized (v.channel e.point.channel)
    e.point.channel d e.source x.mark e.ticket h ((tr e.point.channel d).point n).frames

theorem paidAt (cut : Cut v n) (row : Line v d r n e x) (wrap : 4 ≤ e.ticket) :
    ∃ h, Bill v d n e x h ∧ ∀ g, Bill v d n e x g → g = h := by
  have hi := (B.slice e.point.channel).ticket_lt row.observed.member
  rw [row.observed.locate] at hi
  obtain ⟨i,h,claim⟩ := NativeVote.finish (congrFun cut.cold e.point.channel)
    (cut.done.complete e.point.channel) hi wrap e.point.channel
  have mark := Native.Joint.markUnique claim.paid.install.fresh row.installation.marked.fresh
  subst i
  have site := claim.paid.mark.symm.trans row.installation.release
  have token : h.token = e.token := (Site.mark.inj site).2.1
  have pk := claim.paid.pack
  rw [token] at pk
  refine ⟨h,⟨claim,token,Native.Joint.packUnique pk row.installation.pack,?_,?_⟩,?_⟩
  · intro m lt
    have len : (Tape (v.channel e.point.channel) m).length = m := by simp [Tape]
    exact Lift.stable ⟨congrFun cut.cold _,by rw [len]⟩ (by rwa [len]) claim.paid
  · intro tr
    exact (claim.identified _ claim.before _ _ ((tr _ d).point n).paired).1
  · intro g b
    exact (b.paid.paid.only claim.paid).2

theorem clocked (cut : Cut v n) (tr : Streams v) (c d : D) :
    let z := (tr c d).point n
    Completed (v.channel c) c d n z.atCut z.frames :=
  ((tr c d).point n).paired.completed (cut.done.complete c)

#assert_proof_axioms streams_iff
#assert_proof_axioms turns
#assert_proof_axioms allCuts_iff
#assert_proof_axioms common
#assert_proof_axioms atCut
#assert_proof_axioms paidAt
#assert_proof_axioms clocked
#print axioms paidAt
#print axioms common
#print axioms allCuts_iff
end Q1.Progress.Output.Dispatch
