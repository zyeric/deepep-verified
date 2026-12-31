import EVFreeCall

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

variable (input : DLayout.SharedInput B) (size : ∀ d, Output.Evening.Fits B d)

/-- Strengthen the same first completion. The existential per posting
supplies the reference H and Y. All comparison conclusions use them. -/
structure SolvedCall (v : Pair.Trace B) (m : Nat) : Prop extends FinishedCall input size v m where
  observable :
    let h := history.1.progress.readings m
    let first := history.1.progress.first
    let z := W2.Rise.model input size h first.1
    ∀ a : Posting v, ∃ f X, Definite.Observations input size h first.1 a f X ∧
      ∀ J Z, BasisGraph z a J Z → f = J ∧ X = Z

theorem solvedOf (main : FinishedCall input size v m) : SolvedCall input size v m := by
  refine ⟨main,?_⟩
  intro h first z a
  obtain ⟨f,X,cert,one⟩ := main.eventModel.2.2.2 a
  exact ⟨f,X,Definite.observeCall input size h first.1 cert,one⟩

theorem solved_iff : SolvedCall input size v m ↔ Outcome input size v m :=
  ⟨fun main => (finished_iff input size).mp main.toFinishedCall,
    fun o => solvedOf input size ((finished_iff input size).mpr o)⟩

theorem solvedOnly {l : Nat} (a : SolvedCall input size v m) (b : SolvedCall input size v l) :
    l = m := firstOnly input size a.toFinishedCall b.toFinishedCall

theorem endToEndObserved : CallResult input (SolvedCall input) :=
  withEvidence input (SolvedCall input) (fun cap _ _ => solved_iff input cap)

#assert_proof_axioms solvedOf
#assert_proof_axioms solved_iff
#assert_proof_axioms solvedOnly
#assert_proof_axioms endToEndObserved
#print axioms endToEndObserved
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
