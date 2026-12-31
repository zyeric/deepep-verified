import LWWindow

/-! A single public entry. Only the input and the finite-width bound
are arguments. Both the original witness and the sparse reference are
chosen before an output key or an observation budget is specified. -/
namespace Q1.Progress.Output.Dispatch.Late.PrefixData
open CommVerify.DeepEP.Normal Entrance
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 65536
set_option maxHeartbeats 13500000

variable {B : Launch} (u : DLayout.SharedInput B)
    (fit : ∀ d, Output.Evening.Fits B d) {v : Pair.Trace B}

def Together (v : Pair.Trace B) (m : Nat) :=
  ∃ n, ∃ cut : Cut v n, ∃ h : Provider v n, ∃ a : Source v n u,
    ∃ q : Supplied u fit h cut.done, ∃ control : ControlAt v m n,
    let z := W2.Full.fixedGraph u fit h cut.done
    ModelAt u fit h cut.done a q ∧ Timeline control q ∧ Joined m q ∧
    q.Agree z ∧ Timeline control z ∧ Selected m z

theorem together (m : Nat) : Completed u fit v m ↔ Together u fit v m := by
  constructor
  · rintro ⟨n,cut,h,a,q,control,model,record,active,_⟩
    let z := W2.Full.fixedGraph u fit h cut.done
    exact ⟨n,cut,h,a,q,control,model,record,active,q.agree z,timeline control z,selected (h := h) (done := cut.done) control⟩
  intro result
  obtain ⟨n,cut,h,a,q,control,rest⟩ := result
  exact (completed_iff u fit m).mp ⟨n,cut,h,a,q,control,rest.1,rest.2.1⟩

theorem both (v : Pair.Trace B) :
    (∃ m, Completed u fit v m) ↔ ∃ m, Together u fit v m := by
  constructor
  · rintro ⟨m,run⟩
    exact ⟨m,(together u fit m).mp run⟩
  rintro ⟨m,run⟩
  exact ⟨m,(together u fit m).mpr run⟩

theorem endToEnd (size : Within B) :
    DispatchContract u size.fits ∧
    (∃ m, Together u size.fits (Native.Joint.Execute.actual B) m) ∧
    (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B,
      Report u size.fits w init ∧
      (w.Fair ∧ ReadsLegal w ↔ ∃ m, Together u size.fits w m) ∧
      ∀ fuel m, Online.packed w fuel = (m,.accepted) ↔ m ≤ fuel ∧ Together u size.fits w m) ∧
    ∀ f : Nat → Choice, StreamResult u size.fits f ∧ Report u size.fits (play B f) rfl ∧
      (RetryService (play B f) ∧ SettledSamples (play B f) ∧ Accepted B f ↔
        ∃ m, Together u size.fits (play B f) m) := by
  obtain ⟨general,one,traces,tapes⟩ := pipeline u size
  refine ⟨general,(both u size.fits _).mp one,?_,?_⟩
  · intro w init
    obtain ⟨ans,law⟩ := traces w init
    refine ⟨ans,law.trans (both u size.fits w),?_⟩
    intro fuel m
    rw [ans.success fuel m,together]
  intro f
  obtain ⟨result,answers,law⟩ := tapes f
  exact ⟨result,answers,law.trans (both u size.fits _)⟩

#assert_proof_axioms together
#assert_proof_axioms both
#assert_proof_axioms endToEnd
#print axioms endToEnd
end Q1.Progress.Output.Dispatch.Late.PrefixData
