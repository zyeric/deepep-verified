import ODTrackType

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence

open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join

noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {m : Nat} {X : Execution Pulse.Node Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v m) (done : v.Finished m)
local notation "model0" => W2.Rise.model u fit h done

variable {q : Posting v} {H : Checks q → (W2.Rise.model u fit h done).source.g.E}
    {Y : Execution (Carrier (W2.Rise.model u fit h done) q) Nat} {Z : Execution (Carrier (W2.Rise.model u fit h done) q ⊕ Pulse.Node) Nat}

/-- An equality between the full, ordered receiver lists transports
the cell by its *same* numeric offset, with uniqueness intact. -/
theorem carryCell (post : OnPosting u fit h done X q H Y Z)
    {e : Q1.OccurrenceDelivery.Entry} {i : Nat} {r : Q1.OccurrenceDelivery.Row}
    (cell : Q1.OccurrenceDelivery.SourceCall.Cell (Q1.OccurrenceDelivery.Model.layout u) (Q1.OccurrenceDelivery.Model.actualRows model0) e i r) (k : Nat) (bound : m ≤ k) :
    Q1.OccurrenceDelivery.SourceCall.Cell (Q1.OccurrenceDelivery.Model.layout u) (referenceRows u fit h done q Z k) e i r :=
  Eq.mpr (congrArg (fun rows => Q1.OccurrenceDelivery.SourceCall.Cell (Q1.OccurrenceDelivery.Model.layout u) rows e i r) (post.sampled k bound)) cell

/-- Select the visit on the completion cut. For k ≥ m only the
sampling equality and read proof change. The visit does not. -/
theorem trackCell (cold : v.state 0 = Pair.initial B)
    (post : OnPosting u fit h done X q H Y Z)
    {e : Q1.OccurrenceDelivery.Entry} {i : Nat} {r : Q1.OccurrenceDelivery.Row}
    (cell : Q1.OccurrenceDelivery.SourceCall.Cell (Q1.OccurrenceDelivery.Model.layout u) (Q1.OccurrenceDelivery.Model.actualRows model0) e i r) :
    Tracked u fit h done q H Y Z e := by
  have ref := post.compatible v m ⟨rfl,fun _ _ => rfl⟩ cold
  have each := carryCell u fit h done post cell
  have firstCell : Q1.OccurrenceDelivery.SourceCall.Cell (Q1.OccurrenceDelivery.Model.layout u)
      (referenceRows u fit h done q Z m) e i r := each m (Nat.le_refl m)
  have atM : Located u fit h done q H Y Z m r :=
    locatedAt u fit h done (i := i) (r := r) ref (Nat.le_refl m) firstCell.1
  obtain ⟨d,x,pos⟩ := atM
  refine ⟨i,r,d,x,pos.2.2.1,pos.2.2.2.1,pos.2.2.2.2.1,?_⟩
  intro k bound
  exact ⟨each k bound,(sample_eq u fit h done ref bound x.row).trans pos.2.1,
    hostRead u fit h done ref bound x⟩

#assert_proof_axioms carryCell
#assert_proof_axioms trackCell
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
