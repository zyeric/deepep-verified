import EVCertified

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

open Definite (certify)
variable (input : DLayout.SharedInput B) (size : ∀ d, Output.Evening.Fits B d)

def ClosedAt (reading : Provider v m) (first : First v m) :=
  let z := W2.Rise.model input size reading first.1
  let a := W2.Full.Canon.cells input reading.cold m
  let x := Retag.layered size reading first.1 a
  ModelAt input size reading first.1 a x ∧
  Retag.Relates size reading first.1 z x ∧ Retag.Transport z x ∧
  ∀ post : Posting v, ∃ f X, Definite.Certified input size reading first.1 post f X ∧
    ∀ J Z, BasisGraph z post J Z → f = J ∧ X = Z

/-- Exactly the actual paired trace and its first completed cut. The
postings are logical choices over this trace. They need not be equal
and uniqueness refers to one fixed posting and the Rise model. -/
structure FinishedCall (v : Pair.Trace B) (m : Nat) : Prop where
  history : Timeline input size v m
  eventModel : ClosedAt input size (history.1.progress.readings m) history.1.progress.first

theorem finishCall (o : Outcome input size v m) : FinishedCall input size v m := by
  obtain ⟨model,rel,transport,_,_,g⟩ := o.result
  refine ⟨o.timeline,model,rel,transport,?_⟩
  intro post
  obtain ⟨a,X,present,only⟩ := allPostings g.strength post
  exact ⟨a,X,certify input size (o.timeline.1.progress.readings m)
    o.timeline.1.progress.first.1 present,only⟩

theorem finished_iff : FinishedCall input size v m ↔ Outcome input size v m :=
  ⟨fun main => resultOfTimeline input size main.history,finishCall input size⟩

theorem executionOf (main : FinishedCall input size v m) :
    let h := main.history.1.progress.readings m
    let first := main.history.1.progress.first
    let z := W2.Rise.model input size h first.1
    ∃ f X, Definite.Certified input size h first.1 (Posting.now v) f X ∧
      ∀ J Z, BasisGraph z (Posting.now v) J Z → f = J ∧ X = Z :=
  main.eventModel.2.2.2 (Posting.now v)

theorem firstOnly {l : Nat} (a : FinishedCall input size v m) (b : FinishedCall input size v l) :
    l = m := a.history.2.1 l b.history.1

/-- No external proof of completion, transfer, recording, observed
values, causal coverage or fairness is needed for the unconditional
parts. Fairness characterizes success of the user's own raw history. -/
theorem endToEndCall : CallResult input (FinishedCall input) :=
  withEvidence input (FinishedCall input) (fun size _ _ => finished_iff input size)

#assert_proof_axioms finishCall
#assert_proof_axioms finished_iff
#assert_proof_axioms executionOf
#assert_proof_axioms firstOnly
#assert_proof_axioms endToEndCall
#print axioms endToEndCall
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
