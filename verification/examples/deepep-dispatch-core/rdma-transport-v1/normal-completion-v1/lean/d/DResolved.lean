import DComplete
import DNative
import DSample
import DPrivate

/-! The generic model-level entry point: no execution, Joint, host result
or final row permutation supplied. The fixed-input and generated-graph
cases remain distinguishable in the theorem names and types. -/
namespace Q1.Progress.Output.Dispatch.Entrance
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)

abbrev Served (ready : Q1.Progress.Evening.Provider v n) (finish : v.Finished n)
    (a : Source v n u) :=
  let b := channels u ready finish fit
  Realized b (run b) (rings u ready finish fit) (standard b) (calls b)
    (atCut ready.cold finish) a

theorem consume (ready : Q1.Progress.Evening.Provider v n) (finish : v.Finished n)
    (a : Source v n u) : Served u fit ready finish a := by
  let b := channels u ready finish fit
  exact complete b (run b) (rings u ready finish fit) (standard b) (calls b)
    (atCut ready.cold finish) a ready a.ordered

theorem atEnd (ready : Q1.Progress.Evening.Provider v n) (finish : v.Finished n) :
    ∃ a : Source v n u, Served u fit ready finish a := by
  obtain ⟨a⟩ := realize u ready.cold n
  exact ⟨a,consume u fit ready finish a⟩

theorem eventual (cold : v.state 0 = Pair.initial B) (fair : v.Fair)
    (ok : ∀ k, Q1.Progress.Evening.Full v k) :
    ∃ m, First v m ∧ (∀ i, m ≤ i ↔ v.Finished i) ∧
      (∀ k, Viability.PairTest .history v (fun _ _ => true) k) ∧
      ∀ k, m ≤ k → v.state k = v.state m ∧
        ∃ (h : Q1.Progress.Evening.Provider v k) (done : v.Finished k) (a : Source v k u),
          Served u fit h done a := by
  obtain ⟨m,first,iffDone,after,hist,_⟩ := chooseCut cold fair ok
  refine ⟨m,first,iffDone,hist,?_⟩
  intro k le
  obtain ⟨cut,h,eq⟩ := after k le
  exact ⟨eq,h,cut.done,atEnd u fit h cut.done⟩

#assert_proof_axioms consume
#assert_proof_axioms atEnd
#assert_proof_axioms eventual
#print axioms consume
#print axioms atEnd
#print axioms eventual
end Q1.Progress.Output.Dispatch.Entrance
