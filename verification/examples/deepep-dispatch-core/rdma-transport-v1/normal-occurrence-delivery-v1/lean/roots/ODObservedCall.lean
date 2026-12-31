import ODObservedScan
import ODSourceCall
import ODLayoutFits

/-! One generated layout on one trace and polling execution. Every
posting has one reference for all entries, all loads and all completed
cuts. The full delivery statement and the new receiver view co-exist. -/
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

def ObservedResult (v : Pair.Trace B) (X : Execution Pulse.Node Nat) : Prop :=
  ∃ m, (∀ j, AllSources u fit v j → j = m) ∧ ∃ call : Established u fit v m,
    let live := call.history.1.progress.readings m
    let stop := call.history.1.progress.first.1
    ∀ q : Posting v, ∃ H Y Z, OnPosting u fit live stop X q H Y Z ∧
      (∀ e ∈ sent (batch u), ObservedEntry u fit live stop q H Y Z e) ∧
      ∀ k, m ≤ k →
        ObservedCut u fit live stop q H Z k ∧
        ∀ w ∈ validReceived (referenceRows u fit live stop q Z k),
          w.localExpert < (layout u).width w.dst ∧ w.localExpert < 2147483648 ∧
          w.weightBits < 4294967296 ∧ (weightWord w.weightBits).toNat = w.weightBits

/-- A consumer of a previously selected Result. No second call to the
trace selector occurs in the projection or in the writer proof. -/
theorem observeResult (cold : v.state 0 = Pair.initial B) (small : Fits (layout u))
    (out : Result u fit v X) : ObservedResult u fit v X := by
  obtain ⟨m,only,call,posts⟩ := out
  refine ⟨m,only,call,?_⟩
  intro live stop q
  obtain ⟨H,Y,Z,post,tracks,cuts⟩ := posts q
  have ref := post.compatible v m ⟨rfl,fun _ _ => rfl⟩ cold
  refine ⟨H,Y,Z,post,fun e mem => observeEntry u fit live stop small ref (tracks e mem),?_⟩
  intro k bound
  obtain ⟨proof,bits⟩ := cuts k bound
  exact ⟨observeCut u fit live stop ref bound small proof,bits⟩

/-- The source-level budget uses the number of selected tokens for
each destination, counted once per row even when its IDs repeat. -/
theorem observedTrace (src : LayoutSource.Generated u total)
    (budget : ∀ d r, LayoutSource.selectedRows u total d r ≤ 44739242)
    (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X)
    (service : Transit.Scheduled v) (front : ∃ g, Poll.Frontier v X g)
    (votes : ∀ n, Ballot.Covered v n) :
    ObservedResult u (LayoutSource.fits src budget) v X :=
  observeResult u _ cold (LayoutSource.route src).2.1
    (generatedTrace u (LayoutSource.fits src budget) src cold log service front votes)

/-- Necessity is for the full same-trace call with its references.
It is not a converse of an output permutation alone. -/
theorem observedNecessary (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X)
    (out : ObservedResult u fit v X) :
    Transit.Scheduled v ∧ (∃ g, Poll.Frontier v X g) ∧ ∀ n, Ballot.Covered v n := by
  obtain ⟨m,only,call,posts⟩ := out
  apply (usingStream u fit cold log).mpr
  refine ⟨m,⟨call,?_⟩,only⟩
  intro _ _ q
  obtain ⟨H,Y,Z,post,_⟩ := posts q
  exact ⟨H,Y,Z,post.compatible⟩

theorem observedIff (src : LayoutSource.Generated u total)
    (budget : ∀ d r, LayoutSource.selectedRows u total d r ≤ 44739242)
    (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X) :
    ObservedResult u (LayoutSource.fits src budget) v X ↔
      Transit.Scheduled v ∧ (∃ g, Poll.Frontier v X g) ∧ ∀ n, Ballot.Covered v n :=
  ⟨observedNecessary u _ cold log,
    fun p => observedTrace u src budget cold log p.1 p.2.1 p.2.2⟩

/-- When the launch itself is constructed from the input IDs, the
mask agreement and rank intervals are generated before taking v. -/
theorem observedFromIDs (u : DLayout.SharedInput B) (total : Nat)
    (positive : 0 < total) (divisible : total % 16 = 0) (cap : total / 16 ≤ 1024)
    (range : ∀ s t, t < B.length s → ∀ i : Pos, u.data s t (1544+i.val) ≠ invalid →
      u.data s t (1544+i.val) < total)
    (budget : ∀ d r, LayoutSource.selectedRows u total d r ≤ 44739242)
    {v : Pair.Trace (LayoutSource.launch u total)} {X : Execution Pulse.Node Nat}
    (cold : v.state 0 = Pair.initial (LayoutSource.launch u total)) (log : Poll.Stream v X)
    (service : Transit.Scheduled v) (front : ∃ g, Poll.Frontier v X g)
    (votes : ∀ n, Ballot.Covered v n) :
    ObservedResult (LayoutSource.supplied u total)
      ((LayoutSource.supplied_fits u total).mpr budget) v X :=
  observeResult _ _ cold
    (LayoutSource.route (LayoutSource.generated u positive divisible cap range)).2.1
    (fromIDs u total positive divisible cap range ((LayoutSource.supplied_fits u total).mpr budget)
      cold log service front votes)

#assert_proof_axioms ObservedResult
#assert_proof_axioms observeResult
#assert_proof_axioms observedTrace
#assert_proof_axioms observedNecessary
#assert_proof_axioms observedIff
#assert_proof_axioms observedFromIDs
#print axioms observedTrace
#print axioms observedFromIDs
end
end Q1.OccurrenceDelivery.SourceCall
