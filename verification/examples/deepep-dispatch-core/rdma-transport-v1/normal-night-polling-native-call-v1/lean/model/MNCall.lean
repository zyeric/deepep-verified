import MNCallWork
import MNCallSource
import MNVoteRepair

/-! Consume the raw assumptions once on the supplied trace. The
original run's strict writer and the per-posting graph, all its
cut observations and the unique basis use the very same first end.
The propagation comparison adds no edges to that original run. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead Birth Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 7200000
variable {B : Launch} {v : Pair.Trace B} {m n i j : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {c : D} {w : Word} {l : L}

variable (input : DLayout.SharedInput B) (size : ∀ d, Output.Evening.Fits B d)

structure Established (v : Pair.Trace B) (m : Nat) : Prop extends SolvedCall input size v m where
  causeComparison : Propagation.Common v
  raw : ∀ n, ReadInputs v n
  original :
    let h := history.1.progress.readings m
    let first := history.1.progress.first
    let z := W2.Rise.model input size h first.1
    ∀ a : Posting v, ∃ f X, Definite.Observations input size h first.1 a f X ∧
      OriginalReads z a f X ∧ ∀ J Z, BasisGraph z a J Z → f = J ∧ X = Z

theorem establish (call : SolvedCall input size v m) : Established input size v m := by
  have progress := call.history.1.progress
  have cold := (progress.readings 0).cold
  have incoming := inputsOfProgress progress
  refine ⟨call,((commonInputs_iff cold).mp incoming).2.1,
    fun n => ⟨incoming.writes n,incoming.scans n⟩,?_⟩
  intro h first z a
  obtain ⟨f,X,obs,unique⟩ := call.observable a
  exact ⟨f,X,obs,originalReads progress,unique⟩

theorem fixed_iff : Established input size v m ↔ Outcome input size v m :=
  ⟨fun e => (solved_iff input size).mp e.toSolvedCall,
    fun e => establish input size ((solved_iff input size).mpr e)⟩

theorem specification (cold : v.state 0 = Pair.initial B) :
    Specification input size (Established input size) v cold :=
  specify input size _ (fun _ _ => fixed_iff input size) cold

theorem actual_iff (cold : v.state 0 = Pair.initial B) :
    Inputs v ↔ ∃ m, Established input size v m ∧
      ∀ j, Established input size v j → j = m := by
  rw [inputs_iff cold,(specification input size cold).work]
  constructor
  · rintro ⟨m,hit⟩
    exact ⟨m,hit,fun _ other => solvedOnly input size hit.toSolvedCall other.toSolvedCall⟩
  exact fun ⟨m,hit,_⟩ => ⟨m,hit⟩

theorem finite_iff (cold : v.state 0 = Pair.initial B) (n : Nat) :
    ReadInputs v n ↔ ∃ w m, Viability.PairedSame v w n ∧ Established input size w m :=
  (provide_iff cold).trans ((checked_iff cold n).symm.trans (specification input size cold |>.prefix0 n))

theorem step_iff (cold : v.state 0 = Pair.initial B) (n : Nat) (c : D) :
    ReadInputs v n ∧ Unfinished v n c ↔
      ∃ w m, Move v w n c ∧ n < m ∧ Established input size w m := by
  rw [provide_iff cold,← checked_iff cold n]
  exact (specification input size cold).step n c

/-- The finite test selects a continuation only for that prefix.
The infinite test constrains and finishes the given trajectory itself. -/
theorem endToEndNative : CallResult input (Established input) ∧
    ∀ cap : Within B, ∀ v : Pair.Trace B, v.state 0 = Pair.initial B →
      (Inputs v ↔ ∃ m, Established input cap.fits v m ∧
        ∀ j, Established input cap.fits v j → j = m) ∧
      (∀ n, ReadInputs v n ↔ ∃ w m, Viability.PairedSame v w n ∧
        Established input cap.fits w m) ∧
      ∀ n c, ReadInputs v n ∧ Unfinished v n c ↔
        ∃ w m, Move v w n c ∧ n < m ∧ Established input cap.fits w m :=
  ⟨withEvidence input (Established input) (fun lim _ _ => fixed_iff input lim),
   fun cap _ cold => ⟨actual_iff input cap.fits cold,finite_iff input cap.fits cold,
     step_iff input cap.fits cold⟩⟩

theorem earlySplitSucceeds :
    ∃ w m, Viability.PairedSame Independent.split w 22 ∧
      Established Independent.payload Independent.fits w m ∧
      Inputs w ∧ ¬ ScanOwnerAgreement w ∧ ¬ ScanVoteEpoch w := by
  obtain ⟨w,_,same,progress,_,bad,none⟩ := Ballot.repaired
  have input0 := inputsOfProgress progress
  obtain ⟨k,hit,_⟩ := (actual_iff Independent.payload Independent.fits
    (progress.readings 0).cold).mp input0
  exact ⟨w,k,same,hit,input0,bad,none⟩

#assert_proof_axioms establish
#assert_proof_axioms fixed_iff
#assert_proof_axioms specification
#assert_proof_axioms actual_iff
#assert_proof_axioms finite_iff
#assert_proof_axioms step_iff
#assert_proof_axioms endToEndNative
#assert_proof_axioms earlySplitSucceeds
#print axioms endToEndNative
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
