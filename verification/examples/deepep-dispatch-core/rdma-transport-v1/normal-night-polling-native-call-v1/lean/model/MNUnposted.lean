import MNPrefix
import AMSevenReuse
import EVSevenTrace
import LWTimeout

/-! A posting can be mature even though an actual fullWait in
the prefix has no deposit. This is a separation of posting rules
on an admissible source prefix, not a fault in a completed model. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
open _root_.W2.Stream (Issue Ended Posting waitingAcross)
open Q1.Progress.Evening (Provider)
open Timeout (pause kept preserve)
set_option maxRecDepth 65536
set_option maxHeartbeats 7800000
variable {B : Launch} {v t : Pair.Trace B} {n k m : Nat}

/-- The smallest possible set of sent issues, with the earliest tick
on each issue. Deciding membership may need the entire future. -/
def onlyEnded (v : Pair.Trace B) : Posting v where
  sent i := ∃ e : Ended v, e.issue = i
  tick := Issue.start
  lower _ _ := Nat.le_refl _
  mature e := ⟨⟨e,rfl⟩,Nat.le_of_lt e.waiting.1⟩

theorem every_due_iff :
    (∀ p : Posting v, Cross.Due p n) ↔
      ∀ i : Issue v, ∀ k, i.waiting k → k < n → ∃ e : Ended v, e.issue = i := by
  constructor
  · exact fun f i k wait lt => (f (onlyEnded v) i k wait lt).1
  intro f p i k wait lt
  obtain ⟨e,rfl⟩ := f i k wait lt
  have eq := e.waiting.2.unique wait.2
  exact ⟨(p.mature e).1,Nat.le_trans (p.mature e).2 (Nat.le_of_eq eq)⟩

theorem endedEarly (e : Ended (pause v n)) : e.last < n := by
  obtain ⟨_,line⟩ := e.evidence
  have active := line.path.finishSite
  let c := e.issue.item.point.channel
  apply Classical.byContradiction
  intro late
  have idle : ((pause v n).channel c).site e.last = .idle := by
    change ((if e.last < n then v.offer e.last else ⟨0,fresh .idle⟩).atChannel c).site = .idle
    rw [ite_eq_right late]
    unfold Choice.atChannel
    split <;> rfl
  have bad := idle.symm.trans active
  contradiction

theorem waitNotSent (j : Issue (pause v (k+1))) (seen : j.waiting k) :
    ¬ (onlyEnded (pause v (k+1))).sent j := by
  rintro ⟨e,eq⟩
  have tick := e.waiting
  rw [eq] at tick
  have atK := tick.2.unique seen.2
  have early := endedEarly e
  have order : e.time.wait < e.last := by
    obtain ⟨_,line⟩ := e.evidence
    obtain ⟨_,_,a,b,c⟩ := line.path.order
    exact Nat.lt_trans a (Nat.lt_trans b c)
  exact Nat.not_lt_of_ge (Nat.le_of_lt_succ early) (Nat.lt_of_le_of_lt (Nat.le_of_eq atK.symm) order)

theorem noPost (i : Issue v) (wait : i.waiting k) :
    ¬ Cross.Due (onlyEnded (pause v (k+1))) (k+1) := by
  have seen := waitingAcross (kept v (k+1)) i wait (Nat.lt_succ_self _)
  exact fun due => waitNotSent _ seen (due _ _ seen (Nat.lt_succ_self _)).1

/-- No successful suffix keeps the prescribed posting. The offer
prefix alone does have a successful suffix. -/
structure Separation (v : Pair.Trace B) (n : Nat) (p : Posting v) : Prop where
  cold : v.state 0 = Pair.initial B
  safe : ReadInputs v n
  wait : ∃ i : Issue v, ∃ k, i.waiting k ∧ k < n ∧ ¬ p.sent i
  blocked : ∀ t m, ∀ same : Viability.PairedSame v t n, t.Finished m →
    ∀ q : Posting t, ¬ Cross.Keeps same p q
  success : ∀ u : DLayout.SharedInput B, ∀ fit : ∀ d, Output.Evening.Fits B d,
    ∃ t m, ∃ same : Viability.PairedSame v t n, Established u fit t m ∧
      ∃ q : Posting t, Cross.Keeps same (Posting.atWait v) q

theorem Separation.pending {p : Posting v} (s : Separation v n p) :
    ∀ t, ¬ v.Finished t := by
  intro t done
  have same : Viability.PairedSame v v n := ⟨rfl,fun _ _ => rfl⟩
  exact s.blocked v t same done p
    ⟨fun _ sent _ => ⟨sent,rfl⟩,fun _ sent _ => ⟨sent,rfl⟩⟩

theorem stopped (h : Provider v (k+1)) (i : Issue v) (wait : i.waiting k) :
    Separation (pause v (k+1)) (k+1) (onlyEnded (pause v (k+1))) := by
  have raw := preserve h (kept v (k+1))
  have safe := (provide_iff raw.cold).mpr raw
  have seen := waitingAcross (kept v (k+1)) i wait (Nat.lt_succ_self _)
  have gap := noPost i wait
  refine ⟨raw.cold,safe,⟨_,k,seen,Nat.lt_succ_self _,?_⟩,?_,?_⟩
  · exact waitNotSent _ seen
  · intro t m same done q keep
    exact gap ((Cross.due_iff same (same.1.symm.trans raw.cold) done _).mpr ⟨q,keep⟩)
  intro u fit
  obtain ⟨t,m,same,call,_,due⟩ := (continuation_iff u fit raw.cold (k+1)).mp safe
  exact ⟨t,m,same,call,(due _).mp (Cross.Due.mode .waited _ _)⟩

theorem sevenStops :
    ∃ m, ∃ e : Ended Independent.good, Reuse.Ticket m 0 2 18 e ∧
      let n := e.time.wait+1
      let v := pause Independent.good n
      Separation v n (onlyEnded v) := by
  obtain ⟨m,_,_,_,_,_,e,_,tag,_⟩ := Reuse.sevenReuse
  obtain ⟨_,_,_,call,_⟩ := sevenTrace
  exact ⟨m,e,tag,stopped (call.history.1.progress.readings _) e.issue e.waiting⟩

#assert_proof_axioms every_due_iff
#assert_proof_axioms endedEarly
#assert_proof_axioms waitNotSent
#assert_proof_axioms noPost
#assert_proof_axioms Separation.pending
#assert_proof_axioms stopped
#assert_proof_axioms sevenStops
#print axioms sevenStops
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
