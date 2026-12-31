import EVActual

/-! A finite maximal checked prefix has already finished. On an
admissible infinite tape every earlier prefix has a unique next
effective transition on the paired projection, using the actual offer. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 38000000

variable {B : Launch} {v w : Pair.Trace B} {m n k : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B)

def MaximalAt (v : Pair.Trace B) (n : Nat) :=
  ∀ c w, Move v w n c → ¬ Checked w (n+1)

include cold in
theorem maximal_iff (valid : Checked v n) :
    MaximalAt v n ↔ v.Finished n := by
  constructor
  · intro stuck
    apply (Timeout.finish_iff cold n).mp
    intro c
    apply Classical.byContradiction
    intro off
    obtain ⟨w,move,check⟩ := (immediate_iff cold n c).mp ⟨valid,off⟩
    exact stuck c w move check
  intro done c w move _
  exact moveUnfinished move (done.complete c)

include cold in
theorem maximalResult (n : Nat) :
    Checked v n ∧ MaximalAt v n ↔ ∃ m, m ≤ n ∧ Arrived u fit v m := by
  rw [and_congr_right (fun valid => maximal_iff cold valid),(financedRun u cold fit).finished]
  exact exists_congr fun m => and_congr_right fun _ => (arrived_iff u fit m).symm

def pairCut (v : Pair.Trace B) (i : Nat) := fun c => (v.channel c).cut i

def Next (v : Pair.Trace B) (n i : Nat) :=
  let c := (v.offer i).channel
  FirstChange (pairCut v) n i ∧ FirstChange (v.channel c).cut n i ∧
    Native.Joint.Advance v c i ∧ Move v v i c ∧ Checked v (i+1)

theorem nextOfChange (valid : Provider v (k+1)) (first : FirstChange (pairCut v) n k) :
    Next v n k := by
  let c := (v.offer k).channel
  have strict : (v.channel c).cut (k+1) ≠ (v.channel c).cut k := by
    intro eq
    apply first.2.2
    funext d
    by_cases same : d = c
    · subst d
      exact eq
    exact congrArg (fun x : World => x.cut (B.slice d))
      (Pair.isolated (v.step k) d (fun hit => same hit.symm))
  have move := moved (show Viability.PairedSame v v k from ⟨rfl,fun _ _ => rfl⟩)
    (show (v.offer k).channel = c from rfl)
    (fun eq => strict (congrArg (fun x : World => x.cut (B.slice c)) eq))
  exact ⟨first,⟨first.1,fun i lo hi => congrFun (first.2.1 i lo hi) c,strict⟩,
    Native.Joint.advance valid.cold ⟨rfl,(v.channel c).mono k,strict,move.2.2.2.2⟩,
    move,(checked_iff valid.cold _).mpr valid⟩

theorem boundary_iff (prog : ProgressTo v m) (n : Nat) :
    n < m ↔ ∃ i, Next v n i ∧ i < m ∧ ∀ j, FirstChange (pairCut v) n j → j = i := by
  constructor
  · intro before
    have ne : pairCut v m ≠ pairCut v n := by
      intro eq
      have done : v.Finished n := by
        apply (Timeout.finish_iff (prog.readings 0).cold n).mp
        intro c
        have same : (v.channel c).cut m = (v.channel c).cut n := congrFun eq c
        rw [← same]
        exact prog.first.1.complete c
      exact (Nat.not_le.mpr before) ((prog.first.iff (prog.readings 0).cold n).mpr done)
    obtain ⟨i,le,lt,still,diff⟩ := Native.boundary (Nat.le_of_lt before) ne
    have edge : FirstChange (pairCut v) n i := ⟨le,still,diff⟩
    exact ⟨i,nextOfChange (prog.readings _) edge,lt,fun _ other => other.only edge⟩
  rintro ⟨_,edge,lt,_⟩
  exact Nat.lt_of_le_of_lt edge.1.1 lt

theorem next_iff (prog : ProgressTo v m) (n : Nat) :
    (∃ i, Next v n i) ↔ n < m :=
  ⟨fun ⟨_,x⟩ => Nat.lt_of_le_of_lt x.1.1 (beforeFinish prog.first.1 x.2.2.1),
   fun lt => by obtain ⟨i,edge,_⟩ := (boundary_iff prog n).mp lt; exact ⟨i,edge⟩⟩

#assert_proof_axioms maximal_iff
#assert_proof_axioms maximalResult
#assert_proof_axioms nextOfChange
#assert_proof_axioms boundary_iff
#assert_proof_axioms next_iff
#print axioms maximalResult
#print axioms boundary_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
