import ODObservedCall
import ODChoiceInputs

/-!
The checks now take the original sequence of channel choices, sites and
raw samples. The monitor's prefix condition, eventual effective sampling
and service remain external. The book is constructed from this trace.
The same sufficiency direction works for any specified stream on it.
-/
namespace Q1.OccurrenceDelivery.SourceCall.Choices
open CommVerify.EventGraph (Execution)
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open Q1.Progress.Evening (AtRead)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat} {total : Nat}

variable (u : DLayout.SharedInput B) (src : LayoutSource.Generated u total)
    (budget : ∀ d r, LayoutSource.selectedRows u total d r ≤ 44739242)

/-- Keep the caller's own X. The existence of a frontier is derived
on X from the effective-sample condition on this very trace. -/
theorem fixed (cold : v.state 0 = Pair.initial B) (ok : Conditions v)
    (log : Poll.Stream v X) : ObservedResult u (LayoutSource.fits src budget) v X := by
  have gates := (inputs cold).mp ok
  have front := (Poll.frontier_iff v X).mpr
    ((Poll.arrivals_iff log).mpr (visibleOfNoStale ok.settled.noStale))
  exact observedTrace u src budget cold log gates.service front gates.scans

theorem required (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X)
    (got : ObservedResult u (LayoutSource.fits src budget) v X) : Conditions v := by
  obtain ⟨service,⟨_,front⟩,votes⟩ := observedNecessary u _ cold log got
  exact (inputs cold).mpr (fromPolling cold service log front votes)

theorem onStream (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X) :
    ObservedResult u (LayoutSource.fits src budget) v X ↔ Conditions v :=
  ⟨required u src budget cold log,fun ok => fixed u src budget cold ok log⟩

/-- The existential is non-vacuous. This direction constructs a book;
the converse is valid for any witness on the given trace. -/
theorem someStream (cold : v.state 0 = Pair.initial B) :
    (∃ X, Poll.Stream v X ∧ ObservedResult u (LayoutSource.fits src budget) v X) ↔
      Conditions v := by
  constructor
  · rintro ⟨_,log,out⟩
    exact required u src budget cold log out
  intro ok
  have log := bookOf cold ok
  exact ⟨Poll.book v,log,fixed u src budget cold ok log⟩

/-- One need not supply a trajectory, polling graph or final cut. The
three left-hand conditions still range over the whole input stream. -/
theorem play_iff (f : Nat → Choice) :
    let t := play B f
    (RetryService t ∧ SettledSamples t ∧ Accepted B f) ↔
      Poll.Stream t (Poll.book t) ∧ ObservedResult u (LayoutSource.fits src budget) t (Poll.book t) := by
  intro t
  have cold : t.state 0 = Pair.initial B := rfl
  constructor
  · rintro ⟨service,settled,checked⟩
    have ok : Conditions t := ⟨service,settled,checked⟩
    have log := bookOf cold ok
    exact ⟨log,fixed u src budget cold ok log⟩
  rintro ⟨log,out⟩
  have ok := required u src budget cold log out
  exact ⟨ok.scheduled,ok.settled,ok.checked⟩

#assert_proof_axioms fixed
#assert_proof_axioms required
#assert_proof_axioms onStream
#assert_proof_axioms someStream
#assert_proof_axioms play_iff
#print axioms play_iff
end Q1.OccurrenceDelivery.SourceCall.Choices
