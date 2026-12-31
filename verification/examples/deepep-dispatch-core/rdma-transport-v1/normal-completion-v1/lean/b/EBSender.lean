import EBSCuts
import O1Forward

/-! Channel.replay and accepted for the actual trace. The walk is only
used to compare its sequence of report endpoints. Scan inputs use the
original tag lists, and the grants use the exact measured commit clocks. -/
namespace Q1.Progress.Output.Evening.Sender
open CommVerify.DeepEP.Normal
open CreditBridge.Lift (Reads)
open Output.Port (Sheet channel grants visitAt count Index)
open Extra.Fifo (report)

variable {B : Launch} {v : Pair.Trace B} {c d : D} {n : Nat}
  (w : Sheet v c d n) (walk : R → Chain.Walk)

theorem atClock (s : S) (i : Nat) :
    Clocked ((channel w walk).cfg s) (v.channel c) d s i := by
  intro r k crossed
  have inside := Nat.lt_of_lt_of_le crossed.2 (limit (v.channel c) d s r (i+1))
  let q : Index B c d s := ⟨k,Nat.lt_of_lt_of_eq inside (count B c d s).symm⟩
  change ((channel w walk).rx r s q.val).report = i
  rw [visitAt w walk q]
  exact (((w s q).reader r).actual.path.uniqueStore i crossed).symm

theorem projection (cold : v.state 0 = Pair.initial B) (s : S)
    (scans : ∀ i, i < n → Asked (v.channel c) d s i) (m : Nat) (le : m ≤ n) :
    ∃ z, Prefix ((channel w walk).cfg s) (v.channel c) d s m z :=
  replayCuts (Native.coldChannel v cold c) (count B c d s) rfl
    (fun i hi => scans i (Nat.lt_of_lt_of_le hi le)) (fun i _ => atClock w walk s i)

theorem comparison (cold : v.state 0 = Pair.initial B) (done : v.Finished n) (s : S)
    (scans : ∀ i, i < n → Asked (v.channel c) d s i) (xs : List Chain.Channel.Grant) :
    (channel w walk).replay s (tape (v.channel c) d s n) xs = true ↔
    grants v c d s n = xs ∧ (channel w walk).copied s xs := by
  obtain ⟨z,h⟩ := projection w walk cold s scans n (Nat.le_refl _)
  have played := h.played
  unfold Played at played
  have stop := h.view.scan.exit.trans ((done.complete c).exited d)
  have bills : Chain.Channel.entries z = grants v c d s n := h.entries
  rw [Chain.Channel.replay,played]
  simp only [stop,bills,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,true_and]

theorem replay (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (reads : Reads (v.channel c) d n) (backed : Native.Backed (v.channel c) n) (s : S) :
    (channel w walk).replay s (tape (v.channel c) d s n) (grants v c d s n) = true :=
  (comparison w walk cold done s (fun i hi => asked (reads i hi) s) _).mpr
    ⟨rfl,Output.Port.copied w walk cold backed s⟩

def Matches (v : Pair.Trace B) (c d : D) (n : Nat) (walk : R → Chain.Walk) (s : S) :=
  ∀ r, reported (v.channel c) d s r n =
    ((walk r).log.filter (fun b => b.s == s)).map Chain.Batch.hi

theorem accepted (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (reads : Reads (v.channel c) d n) (backed : Native.Backed (v.channel c) n) (s : S)
    (matchRows : Matches v c d n walk s) :
    (channel w walk).accepted s (tape (v.channel c) d s n) (grants v c d s n) :=
  ⟨replay w walk cold done reads backed s,fun r =>
    (reports (v.channel c) d s r n).trans (matchRows r)⟩

theorem fromTurns (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B)
    (done : v.Finished n) (schedule : All.UsesTurns v) (c d) (walk : R → Chain.Walk) :
    let a := channel (Output.Port.sheet cold (Native.Joint.atEnd cold done) c d) walk
    ∀ s, a.forward s ∧ a.replay s (tape (v.channel c) d s n) (grants v c d s n) = true ∧
      (Matches v c d n walk s → a.accepted s (tape (v.channel c) d s n) (grants v c d s n)) := by
  let sheet := Output.Port.sheet cold (Native.Joint.atEnd cold done) c d
  have reads : Reads (v.channel c) d n := by
    apply CreditBridge.Lift.latest _ _ (Native.coldChannel v cold c)
    intro i _
    rw [Run.values,schedule c,All.cycle_eq]
    split <;> exact World.latestValues _ _ _
  intro a s
  have parent := Output.Port.fromTurns v cold done schedule c d walk s
  have play : a.replay s (tape (v.channel c) d s n) (grants v c d s n) = true :=
    (comparison sheet walk cold done s (fun i hi => asked (reads i hi) s) _).mpr
      ⟨rfl,parent.2.1⟩
  exact ⟨parent.1,play,fun eq => ⟨play,fun r =>
    (reports (v.channel c) d s r n).trans (eq r)⟩⟩

#assert_proof_axioms atClock
#assert_proof_axioms projection
#assert_proof_axioms comparison
#assert_proof_axioms replay
#assert_proof_axioms accepted
#assert_proof_axioms fromTurns
#print axioms comparison
#print axioms replay
#print axioms accepted
#print axioms fromTurns
end Q1.Progress.Output.Evening.Sender
