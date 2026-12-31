import LWPermanent

/-! Client of the computational stopping rule. A successful result
returns the very m used as the first completion in the graph contract.
Completeness and a model witness are conclusions in the forward direction. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal Entrance
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 49152
set_option maxHeartbeats 6500000
variable {B : Launch} (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    {v : Pair.Trace B}

def AtFirst (v : Pair.Trace B) (m : Nat) :=
  ∃ n, ∃ cut : Cut v n, ∃ h : Provider v n, ∃ a : Source v n u,
    ∃ q : Supplied u fit h cut.done, ∃ control : ControlAt v m n,
      ModelAt u fit h cut.done a q ∧ Timeline control q

theorem detected (cold : v.state 0 = Pair.initial B) (fuel i : Nat) :
    Online.packed v fuel = (i,.accepted) ↔ i ≤ fuel ∧ AtFirst u fit v i := by
  constructor
  · intro eq
    have dec := Online.checked u fit cold fuel
    rw [eq] at dec
    obtain ⟨first,_,run⟩ := dec.success.mp rfl
    obtain ⟨m,n,cut,h,a,q,control,model,graph⟩ := permanent_iff.mp run
    have same : i = m := control.firstOnly i first
    subst m
    exact ⟨by simpa using dec.observed.bound.2,n,cut,h,a,q,control,model,graph⟩
  rintro ⟨le,_,_,_,_,_,_,_,track⟩
  rw [track.schedule,Nat.min_eq_right le,ite_eq_left le]

/-- Combines the initial contract, the input-indexed first completion,
and the exact operational answers for all input streams and budgets. -/
theorem verifiedAll (size : Within B) :
    DispatchContract u size.fits ∧
    Permanent u size.fits (Native.Joint.Execute.actual B) ∧
    (∀ v : Pair.Trace B, v.state 0 = Pair.initial B →
      (v.Fair ∧ ReadsLegal v ↔ Permanent u size.fits v) ∧ Monitored u size.fits v ∧
      ∀ fuel, Online.Decision u size.fits v fuel (Online.packed v fuel) ∧
        ∀ i, Online.packed v fuel = (i,.accepted) ↔ i ≤ fuel ∧ AtFirst u size.fits v i) ∧
    ∀ f : Nat → Choice, StreamResult u size.fits f ∧
      (RetryService (play B f) ∧ SettledSamples (play B f) ∧ Accepted B f ↔
        Permanent u size.fits (play B f)) := by
  obtain ⟨entry,actual,history,raw⟩ := allCuts u size
  refine ⟨entry,actual,?_,raw⟩
  intro v cold
  obtain ⟨law,observed,every⟩ := history v cold
  exact ⟨law,observed,fun n => ⟨every n,detected u size.fits cold n⟩⟩

#assert_proof_axioms detected
#assert_proof_axioms verifiedAll
#print axioms verifiedAll
end Q1.Progress.Output.Dispatch.Late
