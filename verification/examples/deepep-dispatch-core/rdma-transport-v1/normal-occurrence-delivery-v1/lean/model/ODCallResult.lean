import ODTrackType

namespace Q1.OccurrenceDelivery.SourceCall
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting)
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open Model (batch layout UniqueOwners)
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Q1.Progress.Output.Evening.Fits B d)

/-- All data here are outputs. The original call is selected before q.
    Per posting, each input position has a stable visit as well as the
    full delivery and word bounds of the reference at each cut. -/
def Result (v : Pair.Trace B) (X : Execution Pulse.Node Nat) : Prop :=
  ∃ m, (∀ j, AllSources u fit v j → j = m) ∧ ∃ call : Established u fit v m,
    let live := call.history.1.progress.readings m
    let stop := call.history.1.progress.first.1
    ∀ q : Posting v, ∃ H Y Z, OnPosting u fit live stop X q H Y Z ∧
      (∀ e ∈ sent (batch u), Tracked u fit live stop q H Y Z e) ∧
      ∀ k, m ≤ k →
        let rows := referenceRows u fit live stop q Z k
        Q1.OccurrenceDelivery.Delivery (batch u) (layout u) rows ∧
        ∀ w ∈ validReceived rows, w.localExpert < (layout u).width w.dst ∧
          w.localExpert < 2147483648 ∧ w.weightBits < 4294967296 ∧
          (weightWord w.weightBits).toNat = w.weightBits

#assert_proof_axioms Result
end
end Q1.OccurrenceDelivery.SourceCall
