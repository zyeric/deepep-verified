import LWDispatch
import LWTimeout

/-! Tie the one-pass cursor to the entire theorem. Continuations quantify
over the exact initial choices and include unfair ones. A positive verdict
supplies both the RC witness and a graph at the queried cut. Equality of
independently supplied graphs is deliberately not required. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal Entrance
open Q1.Progress.Evening (Provider)
open Timeout (status)
set_option maxRecDepth 32768
set_option maxHeartbeats 6500000
variable {B : Launch} (u : DLayout.SharedInput B)
    (fit : ∀ d, Output.Evening.Fits B d) {v : Pair.Trace B} {k : Nat}

theorem ready_iff (v : Pair.Trace B) : ReadyAt u fit v ↔ CompleteRun u fit v := by
  refine ⟨enrich,fun ok => ?_⟩
  obtain ⟨cold,accept⟩ := necessary ok
  exact (dispatch_iff u fit cold).mp accept

def Certified (v : Pair.Trace B) (k : Nat) :=
  ∃ m n, ∃ cut : Cut v n, ∃ h : Provider v n, ∃ a : Source v n u,
    ∃ q : Supplied u fit h cut.done,
      ControlAt v m n ∧ ModelAt u fit h cut.done a q ∧ m ≤ k ∧
      ∃ p : Provider v k, ∃ fin : v.Finished k,
        (∃ b y, ModelAt u fit p fin b y) ∧ ∀ z : Supplied u fit p fin, OutputAt z ∧ q.Agree z

theorem certified_iff (cold : v.state 0 = Pair.initial B) (k : Nat) :
    status v k = .accepted ↔ Certified u fit v k := by
  constructor
  · intro yes
    have ready := (Timeout.accepted_iff u fit cold k).mp yes v ⟨rfl,fun _ _ => rfl⟩
    obtain ⟨m,n,cut,h,a,q,watch,model,all⟩ := enrich ready
    have le := (watch.exactCuts k).mpr ((Timeout.accept cold k).mp yes).2
    exact ⟨m,n,cut,h,a,q,watch,model,le,all k le⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,p,fin,_⟩
    exact (Timeout.accept cold k).mpr ⟨p,fin⟩

structure Monitored (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (v : Pair.Trace B) : Prop where
  accepted : ∀ k, status v k = .accepted ↔
    ∀ z, Viability.PairedSame v z k → CompleteRun u fit z
  certified : ∀ k, status v k = .accepted ↔ Certified u fit v k
  rejected : ∀ k, (∃ i, status v k = .rejected i) ↔
    ∀ z, Viability.PairedSame v z k → ¬ CompleteRun u fit z
  pending : ∀ k, status v k = .pending ↔
    (∃ z, Viability.PairedSame v z k ∧ CompleteRun u fit z) ∧
    ∃ y, Viability.PairedSame v y k ∧ ¬ CompleteRun u fit y
  first : CompleteRun u fit v ↔
    ∃ m, First v m ∧ ∀ k, status v k = if m ≤ k then .accepted else .pending
  fault : ReadFailure v ↔
    ∃ i, Fault v i ∧ ∀ k, status v k = if i < k then .rejected i else .pending
  stalled : ReadsLegal v ∧ ¬ v.Fair ↔ ∀ k, status v k = .pending

theorem monitor (cold : v.state 0 = Pair.initial B) : Monitored u fit v := by
  refine ⟨?_,certified_iff u fit cold,?_,?_,
    (ready_iff u fit v).symm.trans (Timeout.success u fit cold),
    Timeout.failure cold,Timeout.timeout cold⟩
  · intro n
    simpa only [ready_iff] using Timeout.accepted_iff u fit cold n
  · intro n
    simpa only [ready_iff] using Timeout.rejected_iff u fit cold n
  · intro n
    simpa only [ready_iff] using Timeout.pending_iff u fit cold n

/-- Public, independently importable entry. No trajectory, completion,
Joint, clock, mapping, device graph or answer is an input. -/
theorem full (size : Within B) :
    DispatchContract u size.fits ∧
    (∀ v : Pair.Trace B, v.state 0 = Pair.initial B → Monitored u size.fits v) ∧
    ∀ f : Nat → Choice, StreamResult u size.fits f ∧ Monitored u size.fits (play B f) := by
  have main := dispatch u size
  exact ⟨main,fun _ => monitor u size.fits,fun f =>
    ⟨main.streams f,monitor u size.fits rfl⟩⟩

#assert_proof_axioms ready_iff
#assert_proof_axioms certified_iff
#assert_proof_axioms monitor
#assert_proof_axioms full
#print axioms monitor
#print axioms full
end Q1.Progress.Output.Dispatch.Late
