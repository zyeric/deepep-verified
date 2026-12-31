import ODAtOutput
import ODChoiceCall
import ODReceiveCardinality
import ODSignAddress

/-! A classified output pair is already available at each visit.
    Other pairs need the same actual address and non-initial source.
    The posting and graph are fixed before quantifying over cuts. -/
namespace Q1.OccurrenceDelivery.SourceCall
open CommVerify.EventGraph (Execution)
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

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat} {total : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Q1.Progress.Output.Evening.Fits B d)

def AtResult (v : Pair.Trace B) (X : Execution Pulse.Node Nat) : Prop :=
  ∃ m, (∀ j, AllSources u fit v j → j = m) ∧ ∃ call : Established u fit v m,
    let live := call.history.1.progress.readings m
    let stop := call.history.1.progress.first.1
    ∀ q : Posting v, ∃ H Y Z, OnPosting u fit live stop X q H Y Z ∧
      (∀ e ∈ sent (batch u), ObservedEntry u fit live stop q H Y Z e) ∧
      ∀ k, m ≤ k →
        ObservedCut u fit live stop q H Z k ∧
        (∀ w ∈ validReceived (referenceRows u fit live stop q Z k),
          w.localExpert < (layout u).width w.dst ∧ w.localExpert < 2147483648 ∧
          w.weightBits < 4294967296 ∧ (weightWord w.weightBits).toNat = w.weightBits) ∧
          ActualPairs u fit live stop q H Z k ∧ AtOutput u fit live stop q H Z k

theorem atResult (cold : v.state 0 = Pair.initial B)
    (out : ObservedResult u fit v X) : AtResult u fit v X := by
  obtain ⟨m,only,call,posts⟩ := out
  refine ⟨m,only,call,?_⟩
  intro live stop q
  obtain ⟨H,Y,Z,post,entries,cuts⟩ := posts q
  have ref := post.compatible v m ⟨rfl,fun _ _ => rfl⟩ cold
  refine ⟨H,Y,Z,post,entries,?_⟩
  intro k bound
  obtain ⟨cut,bits⟩ := cuts k bound
  exact ⟨cut,bits,supplyPairs u fit live stop ref bound,atOutput u fit live stop ref bound⟩

theorem observedOfAt (out : AtResult u fit v X) : ObservedResult u fit v X := by
  obtain ⟨m,only,call,posts⟩ := out
  refine ⟨m,only,call,?_⟩
  intro live stop q
  obtain ⟨H,Y,Z,post,entries,cuts⟩ := posts q
  exact ⟨H,Y,Z,post,entries,fun k bound => ⟨(cuts k bound).1,(cuts k bound).2.1⟩⟩

theorem atStream (src : LayoutSource.Generated u total)
    (budget : ∀ d r, LayoutSource.selectedRows u total d r ≤ 44739242)
    (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X) :
    AtResult u (LayoutSource.fits src budget) v X ↔ Choices.Conditions v := by
  have lifted : AtResult u (LayoutSource.fits src budget) v X ↔
      ObservedResult u (LayoutSource.fits src budget) v X :=
    ⟨observedOfAt u _,atResult u _ cold⟩
  exact lifted.trans (Choices.onStream u src budget cold log)

#assert_proof_axioms atResult
#assert_proof_axioms observedOfAt
#assert_proof_axioms atStream
end
end Q1.OccurrenceDelivery.SourceCall
