import DResolved
import DExercise
import DContrast

/-! Closed witness. Take RC's actual trajectory and common cut once.
All rows and field checks below use the same two observers. In particular
the last queue position reaches a different generation than its RDMA
ticket without selecting an order for the two senders. -/
namespace Q1.Progress.Output.Dispatch.Wrap
open CommVerify.DeepEP.Normal CommVerify.EventGraph
open Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000

theorem fits (d : D) : Output.Evening.Fits B d := Dispatch.enough (by decide +kernel) d

variable {n : Nat} (ready : Q1.Progress.Evening.Provider v n) (finish : v.Finished n)
    (a : Source v n input)

def NonemptyCase :=
  let b := channels input ready finish fits
  let y := run b
  let size := rings input ready finish fits
  let usual := standard b
  let clock := calls b
  let cut := atCut ready.cold finish
  let g := Ordered.shell b y size usual clock cut
  let z := Ordered.view b y size usual clock cut a.g
  let o := Ordered.host b y size usual clock cut a.g
  Served input fits ready finish a ∧
    Exercise z o (Collate.maps g a.g a.m) (Ordered.stage g a.g a.write)
      (Ordered.stage g a.g a.read) ∧
    (∀ d, Bad cut z d)

theorem active : NonemptyCase ready finish a := by
  have h := consume input fits ready finish a
  let b := channels input ready finish fits
  refine ⟨h,?_,?_⟩
  · exact exercise h.joint.fields
  · exact (contrast h.joint (zero b)).2.1

theorem customer :
    ∃ n, ∃ cut : Cut v n, Fixed v n ∧
      (∀ k, Viability.PairTest .history v (fun _ _ => true) k) ∧
      ∃ h : Q1.Progress.Evening.Provider v n, ∃ a : Source v n input,
        NonemptyCase h cut.done a := by
  obtain ⟨n,cut,fixed⟩ := common (v := v) rfl fair
  have h : Q1.Progress.Evening.Provider v n := Q1.Progress.Evening.actual B n
  obtain ⟨a⟩ := realize input cut.cold n
  exact ⟨n,cut,fixed,(retained h cut.done).2.1,h,a,active h cut.done a⟩

#assert_proof_axioms fits
#assert_proof_axioms active
#assert_proof_axioms customer
#print axioms customer
end Q1.Progress.Output.Dispatch.Wrap
