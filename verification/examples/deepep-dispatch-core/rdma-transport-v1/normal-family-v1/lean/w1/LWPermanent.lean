import LWCarry
import LWDense

/-! A single graph chosen before the clocks and queries. The CPU cursor
reports the first completion of this very execution. Every completed
index can use the graph at the common RC cut, even when k < n. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal Entrance
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 49152
set_option maxHeartbeats 7200000
variable {B : Launch} {v : Pair.Trace B} {m n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}

def Profile (v : Pair.Trace B) (m : Nat) :=
  ∀ fuel, Online.packed v fuel =
    (min fuel m, if m ≤ fuel then Timeout.Verdict.accepted else .pending)

theorem profile (control : ControlAt v m n) : Profile v m := by
  have cold := (control.supply 0).cold
  have steps (k : Nat) : Timeout.status v k =
      if m ≤ k then Timeout.Verdict.accepted else .pending := by
    split
    · exact (Timeout.accept cold k).mpr ⟨control.supply k,(control.exactCuts k).mp (by assumption)⟩
    next early =>
      exact (Timeout.pending cold k).mpr ⟨control.supply k,fun f => early ((control.exactCuts k).mpr f)⟩
  intro fuel
  have seen : Online.Stopped v 0 fuel (Online.packed v fuel) := by
    rw [Online.packed_eq]
    exact Online.position v fuel
  generalize obs : Online.packed v fuel = z at seen ⊢
  have hi : z.1 ≤ fuel := by simpa using seen.bound.2
  have cap : z.1 ≤ m := by
    apply Nat.le_of_not_lt
    intro lt
    have pending := seen.earlier m (Nat.zero_le _) lt
    rw [steps,ite_eq_left (Nat.le_refl _)] at pending
    contradiction
  have last := seen.atStop
  rw [steps] at last
  by_cases le : m ≤ z.1
  · have eq := Nat.le_antisymm cap le
    rw [ite_eq_left le] at last
    rw [Nat.min_eq_right (Nat.le_trans le hi),ite_eq_left (Nat.le_trans le hi)]
    exact Prod.ext eq last.symm
  rw [ite_eq_right le] at last
  have ends : z.1 = fuel := (seen.limit last.symm).trans (Nat.zero_add _)
  rw [ends] at le
  rw [Nat.min_eq_left (show fuel ≤ m by omega),ite_eq_right le]
  exact Prod.ext ends last.symm

structure Timeline (control : ControlAt v m n) (q : Supplied u fit h done) : Prop where
  schedule : Profile v m
  decisions : ∀ fuel, Online.Decision u fit v fuel (Online.packed v fuel)
  supported : ∀ k, ∀ live : m ≤ k,
    Preserved q (control.supply k) ((control.exactCuts k).mp live)
  admitted : ∀ k, (m ≤ k ↔ ∃ p : Provider v k, ∃ fin : v.Finished k, Preserved q p fin)
  anyGraph : ∀ k, ∀ p : Provider v k, ∀ fin : v.Finished k, ∀ z : Supplied u fit p fin,
    OutputAt z ∧ q.Agree z ∧ Preserved z h done

theorem timeline (control : ControlAt v m n) (q : Supplied u fit h done)
    : Timeline control q := by
  refine ⟨profile control,Online.checked u fit h.cold,
    fun _ _ => preserved q _ _,?_,fun _ _ _ z => ⟨output z,q.agree z,preserved z _ _⟩⟩
  intro k
  constructor
  · intro le
    exact ⟨control.supply k,(control.exactCuts k).mp le,preserved q _ _⟩
  rintro ⟨_,fin,_⟩
  exact (control.exactCuts k).mpr fin

def Permanent (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (v : Pair.Trace B) :=
  ∃ m n, ∃ cut : Cut v n, ∃ ready : Provider v n, ∃ a : Source v n u,
    ∃ q : Supplied u fit ready cut.done, ∃ control : ControlAt v m n,
      ModelAt u fit ready cut.done a q ∧ Timeline control q

theorem permanent_iff : CompleteRun u fit v ↔ Permanent u fit v := by
  constructor
  · intro ok
    obtain ⟨m,n,cut,p,a,q,control,model,_⟩ := ok
    exact ⟨m,n,cut,p,a,q,control,model,timeline control q⟩
  rintro ⟨_,_,cut,ready,_,_,control,model,_⟩
  exact finishAt cut control.fixed ready control.first model

/-- No choice of graph, termination, provider or host answer is assumed. -/
theorem allCuts (u : DLayout.SharedInput B) (size : Within B) :
    DispatchContract u size.fits ∧
    Permanent u size.fits (Native.Joint.Execute.actual B) ∧
    (∀ v : Pair.Trace B, v.state 0 = Pair.initial B →
      (v.Fair ∧ ReadsLegal v ↔ Permanent u size.fits v) ∧
      Monitored u size.fits v ∧ ∀ fuel, Online.Decision u size.fits v fuel (Online.packed v fuel)) ∧
    ∀ f : Nat → Choice, StreamResult u size.fits f ∧
      (RetryService (play B f) ∧ SettledSamples (play B f) ∧ Accepted B f ↔
        Permanent u size.fits (play B f)) := by
  obtain ⟨run,hist,raw⟩ := Online.verified u size
  refine ⟨run,permanent_iff.mp run.constructed,?_,?_⟩
  · exact fun z init => ⟨(run.specified z init).trans permanent_iff,(hist z init).1,
      Online.checked u size.fits init⟩
  exact fun f => ⟨(raw f).1,(raw f).1.exact.trans permanent_iff⟩

#assert_proof_axioms profile
#assert_proof_axioms timeline
#assert_proof_axioms permanent_iff
#assert_proof_axioms allCuts
#print axioms allCuts
end Q1.Progress.Output.Dispatch.Late
