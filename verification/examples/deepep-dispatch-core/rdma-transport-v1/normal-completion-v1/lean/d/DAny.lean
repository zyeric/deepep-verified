import DCompareGiven
import DConcrete
import DResolved

/-! No preselected cut, receiver, cell provider, or graph. Use one
RC common cut of the input trace. At every completed cut the same
construction exists, and even an arbitrary valid supplied observation
has the same answers and exact service times. -/
namespace Q1.Progress.Output.Dispatch.Entrance
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 3400000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)

def Available (ready : Q1.Progress.Evening.Provider v n) (done : v.Finished n) :=
  ∃ a : Source v n u, ∃ q : Supplied u fit ready done,
    Served u fit ready done a ∧ SameGraph u fit ready done a q

theorem available (ready : Q1.Progress.Evening.Provider v n) (done : v.Finished n) :
    Available u fit ready done := by
  obtain ⟨a⟩ := realize u ready.cold n
  obtain ⟨q,h⟩ := concrete u fit ready done a
  exact ⟨a,q,consume u fit ready done a,h⟩

def ReadyAt (v : Pair.Trace B) :=
  ∃ m n, ∃ cut : Cut v n, First v m ∧ m ≤ n ∧ (∀ k, m ≤ k ↔ v.Finished k) ∧
    Fixed v n ∧ (∀ k, Viability.PairTest .history v (fun _ _ => true) k) ∧
    ∃ h : Q1.Progress.Evening.Provider v n, ∃ a : Source v n u, ∃ q : Supplied u fit h cut.done,
      Served u fit h cut.done a ∧ SameGraph u fit h cut.done a q ∧
      ∀ k, m ≤ k → v.state k = v.state n ∧
        ∃ p : Q1.Progress.Evening.Provider v k, ∃ done : v.Finished k,
          Available u fit p done ∧ ∀ external : Supplied u fit p done, q.Agree external

theorem scheduled (cold : v.state 0 = Pair.initial B) (fair : v.Fair)
    (prefixes : ∀ k, Q1.Progress.Evening.Provider v k) :
    ReadyAt u fit v := by
  obtain ⟨n,cut,fixed⟩ := common cold fair
  obtain ⟨m,first⟩ := earliest cut.done
  have le := first.2 _ cut.done
  let h := prefixes n
  obtain ⟨a,q,both,one⟩ := available u fit h cut.done
  refine ⟨m,n,cut,first,le,first.iff cold,fixed,(retained h cut.done).2.1,h,a,q,both,one,?_⟩
  intro k bound
  have done := (first.iff cold k).mp bound
  have state := (first.1.stays k bound).trans (first.1.stays n le).symm
  exact ⟨state,prefixes k,done,available u fit (prefixes k) done,fun ext => q.agree ext⟩

theorem runOnce : ReadyAt u fit (Native.Joint.Execute.actual B) :=
  scheduled u fit rfl (Native.Joint.Execute.fair B) (Q1.Progress.Evening.actual B)

#assert_proof_axioms available
#assert_proof_axioms scheduled
#assert_proof_axioms runOnce
#print axioms runOnce
end Q1.Progress.Output.Dispatch.Entrance
