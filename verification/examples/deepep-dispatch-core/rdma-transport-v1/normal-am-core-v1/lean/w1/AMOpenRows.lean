import AMAligned
import AMGuard
import AMAcross

/-! A prefix of the original trace can contain copies whose receiver
will never be reached on that trace. They already determine the row
on every completed continuation. Both directions below use the same
ticket, destination, reader, dense rank and copy tick. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
open Entrance
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Issue Ended issuedRow endedRow reverse)
set_option maxRecDepth 65536
set_option maxHeartbeats 15500000

variable {B : Launch} {v w : Pair.Trace B} {n k m : Nat} {t : Clocks}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m}

/-- Completion on w gives a dense-row witness even for a copy
which has no wait, no deposit or no receiver on v. -/
theorem actual (same : Viability.PairedSame v w n) (done : w.Finished m)
    (i : Issue v) (lt : i.start < n) : Actual w i.d i.r m i.item := by
  let j := i.across same lt
  let c := i.item.point.channel
  let q := w.channel c
  have last : taken q i.d i.r m = (B.slice c).rows i.d i.r :=
    ((done.complete c).windows i.d i.r).2.1
  have bound : i.item.point.index < issued q i.d i.r (i.start+1) := j.action.output.2
  refine ⟨i.member,i.locate,j.action,?_⟩
  change i.item.point.index < taken q i.d i.r m
  rw [last]
  exact Nat.lt_of_lt_of_le bound (Forward.tail_bound ((q.sound (i.start+1)).endp i.d i.r).reached)

def row (same : Viability.PairedSame v w n) (done : w.Finished m)
    (i : Issue v) (lt : i.start < n) : Direct.Row w i.d m :=
  ⟨i.r,i.item,actual same done i lt⟩

structure Originating (v : Pair.Trace B) (n : Nat) where
  issue : Issue v
  copied : issue.start < n

structure Positioned (w : Pair.Trace B) (m n : Nat) where
  domain : D
  receiver : Direct.Row w domain m
  copied : receiver.item.clock < n

def toRow (same : Viability.PairedSame v w n) (done : w.Finished m)
    (x : Originating v n) : Positioned w m n :=
  ⟨x.issue.d,row same done x.issue x.copied,x.copied⟩

def toIssue (same : Viability.PairedSame v w n) (y : Positioned w m n) : Originating v n :=
  ⟨(issuedRow y.receiver).across (_root_.W2.Stream.reverse same) y.copied,y.copied⟩

theorem backIssue (same : Viability.PairedSame v w n) (done : w.Finished m)
    (x : Originating v n) : toIssue same (toRow same done x) = x := rfl

theorem backRow (same : Viability.PairedSame v w n) (done : w.Finished m)
    (y : Positioned w m n) : toRow same done (toIssue same y) = y := rfl

/-- On rows already received the entire eleven-clock record agrees.
This statement compares the supplied trajectories v and w directly. -/
theorem clocks (cold : v.state 0 = Pair.initial B) (same : Viability.PairedSame v w n)
    (e : Ended v) (lt : e.last < n)
    (l : Line w e.issue.d e.issue.r m e.issue.item t) : e.time = t :=
  (W2Cut.lineAcross cold same (Nat.le_refl n) (e.lineAt lt)).unique l

theorem receiver_iff (cold : v.state 0 = Pair.initial B) (same : Viability.PairedSame v w n)
    (i : Issue v) (l : Line w i.d i.r m i.item t) (le : k ≤ n) :
    (∃ e : Ended v, e.issue = i ∧ e.last < k) ↔ t.finish < k := by
  constructor
  · rintro ⟨e,rfl,early⟩
    rw [← clocks cold same e (Nat.lt_of_lt_of_le early le) l]
    exact early
  intro early
  let x : Direct.Row w i.d m := ⟨i.r,i.item,l.observed⟩
  let e := endedRow x l
  have before : e.last < n := Nat.lt_of_lt_of_le early le
  exact ⟨e.across (_root_.W2.Stream.reverse same) (same.1.symm.trans cold) before,rfl,early⟩

/-- One entry of the completed graph, shared for every intermediate
control cut and every posting. The clocks after n describe w alone. -/
theorem receipt {z : Supplied u fit h done} (main : Endpoint z)
    (same : Viability.PairedSame v w n) (i : Issue v) (lt : i.start < n) :
    let y := row same done i lt
    ∃ j t l, EvidenceAt z y j t l ∧ BothReads z y j ∧ t.copy = i.start ∧
      (∀ op : W2.Full.Op, ∀ k,
        W2.Full.prefixAt z k (op.event z.source y) ↔ op.tick t < k) ∧
      (∀ k, k ≤ n → ((∃ e : Ended v, e.issue = i ∧ e.last < k) ↔ t.finish < k)) ∧
      (∀ e : Ended v, e.issue = i → e.last < n → e.time = t) ∧
      ∀ j' t' l', EvidenceAt z y j' t' l' → j' = j ∧ t' = t ∧ l' = l := by
  let y := row same done i lt
  obtain ⟨j,t,l,ev,only⟩ := entry z y
  have cold := same.1.trans h.cold
  have line : Line w i.d i.r m i.item t := ev.path.batch.line
  refine ⟨j,t,l,ev,bothReads z y ev,line.action,?_,
    fun _ le => receiver_iff cold same i line le,?_,only⟩
  · exact fun op k => (Night.restricted z y main.data.timing ev k).1 op
  intro e eq early
  have target : Line w e.issue.d e.issue.r m e.issue.item t := by rw [eq]; exact line
  exact clocks cold same e early target

#assert_proof_axioms actual
#assert_proof_axioms row
#assert_proof_axioms toRow
#assert_proof_axioms toIssue
#assert_proof_axioms backIssue
#assert_proof_axioms backRow
#assert_proof_axioms clocks
#assert_proof_axioms receiver_iff
#assert_proof_axioms receipt
#print axioms receipt
end Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
