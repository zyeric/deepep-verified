import ODAtFinishTest
import NWWholeBoth

namespace Q1.OccurrenceDelivery.SourceCall
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting)
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open Model (batch layout)
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Q1.Progress.Output.Evening.Fits B d)

/-- Preserve the exact posting witnesses for the supplied X. They also
work for every other graph meeting the two global tests on this v. -/
def FixedPosting (v : Pair.Trace B) (X : Execution Pulse.Node Nat) : Prop :=
  ∃ m, (∀ j, AllSources u fit v j → j = m) ∧ ∃ call : Established u fit v m,
    let live := call.history.1.progress.readings m
    let stop := call.history.1.progress.first.1
    ∀ q : Posting v, ∃ H Y Z, OnPosting u fit live stop X q H Y Z ∧
      (∀ G : Execution Pulse.Node Nat,
        Consistent (Poll.Whole.allIssues v) (Poll.Whole.visible v G) →
        Poll.Whole.AllSteps v G → OnPosting u fit live stop G q H Y Z) ∧
      (∀ e ∈ sent (batch u), ObservedEntry u fit live stop q H Y Z e) ∧
      ∀ k, m ≤ k →
        ObservedCut u fit live stop q H Z k ∧
        (∀ w ∈ validReceived (referenceRows u fit live stop q Z k),
          w.localExpert < (layout u).width w.dst ∧ w.localExpert < 2147483648 ∧
          w.weightBits < 4294967296 ∧ (weightWord w.weightBits).toNat = w.weightBits) ∧
          ActualPairs u fit live stop q H Z k ∧ AtOutput u fit live stop q H Z k


theorem fixedPostingOfAt (cold : v.state 0 = Pair.initial B)
    (out : AtResult u fit v X) : FixedPosting u fit v X := by
  obtain ⟨m,only,call,posts⟩ := out
  refine ⟨m,only,call,?_⟩
  intro live stop q
  obtain ⟨H,Y,Z,p,entries,cuts⟩ := posts q
  refine ⟨H,Y,Z,p,?_,entries,cuts⟩
  intro G valid signs
  have ref := p.compatible v m ⟨rfl,fun _ _ => rfl⟩ cold
  obtain ⟨link,reads,log⟩ := ref.stream G ((Poll.Whole.streamIffWhole (v := v) (X := G) cold).mpr ⟨valid,signs⟩)
  exact ⟨p.compatible,link,reads,log,p.sampled,p.indexed,p.delivered⟩

theorem atOfFixedPosting (out : FixedPosting u fit v X) : AtResult u fit v X := by
  obtain ⟨m,only,call,posts⟩ := out
  refine ⟨m,only,call,?_⟩
  intro live stop q
  obtain ⟨H,Y,Z,p,_,entries,cuts⟩ := posts q
  exact ⟨H,Y,Z,p,entries,cuts⟩

theorem fixedPostingIff (cold : v.state 0 = Pair.initial B) :
    FixedPosting u fit v X ↔ AtResult u fit v X :=
  ⟨atOfFixedPosting u fit,fixedPostingOfAt u fit cold⟩

/-- Characterize every admissible graph once there is an output.
No fresh fit, call, trace, posting witness or cut-dependent choice. -/
theorem atGraphIff (cold : v.state 0 = Pair.initial B) (out : AtResult u fit v X)
    (G : Execution Pulse.Node Nat) :
    AtResult u fit v G ↔ Consistent (Poll.Whole.allIssues v) (Poll.Whole.visible v G) ∧
      Poll.Whole.AllSteps v G := by
  constructor
  · intro another
    exact (Poll.Whole.streamIffWhole (v := v) (X := G) cold).mp
      ((finishTest_iff cold).mp (finishTestOfAt u fit cold another)).1
  · rintro ⟨valid,signs⟩
    obtain ⟨m,only,call,posts⟩ := fixedPostingOfAt u fit cold out
    refine ⟨m,only,call,?_⟩
    intro live stop q
    obtain ⟨H,Y,Z,_,all,entries,cuts⟩ := posts q
    exact ⟨H,Y,Z,all G valid signs,entries,cuts⟩

theorem badGraphExcluded (cold : v.state 0 = Pair.initial B) :
    ¬ AtResult u fit v (Poll.Whole.bad X) := by
  intro out
  exact Poll.Whole.notStreamBad ((finishTest_iff cold).mp (finishTestOfAt u fit cold out)).1

/-- All checked signs and all observed writer identities can hold while
the very same call is excluded for every possible fit. -/
theorem graphSeparation (cold : v.state 0 = Pair.initial B) (out : AtResult u fit v X) :
    Poll.Whole.bad X ≠ X ∧ Poll.Whole.AllSteps v (Poll.Whole.bad X) ∧
      (∀ r, Poll.Whole.Observed v r → (Poll.Whole.bad X).readsFrom r = (Poll.book v).readsFrom r) ∧
      ∀ fit' : ∀ d, Q1.Progress.Output.Evening.Fits B d,
        ¬ AtResult u fit' v (Poll.Whole.bad X) := by
  have log := ((finishTest_iff cold).mp (finishTestOfAt u fit cold out)).1
  obtain ⟨ne,edges,rf,_,_⟩ := Poll.Whole.checksWithoutValid cold log
  exact ⟨ne,edges,rf,fun other => badGraphExcluded u other cold⟩

#assert_proof_axioms fixedPostingOfAt
#assert_proof_axioms fixedPostingIff
#assert_proof_axioms atGraphIff
#assert_proof_axioms badGraphExcluded
#assert_proof_axioms graphSeparation
end
end Q1.OccurrenceDelivery.SourceCall
