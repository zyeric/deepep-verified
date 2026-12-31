import ODTrackVisit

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

theorem track (cold : v.state 0 = Pair.initial B)
    (post : OnPosting u fit h done X q H Y Z) (route : u.Routed)
    (small : Q1.OccurrenceDelivery.Fits (Q1.OccurrenceDelivery.Model.layout u)) (part : Q1.OccurrenceDelivery.Model.UniqueOwners (Q1.OccurrenceDelivery.Model.batch u) (Q1.OccurrenceDelivery.Model.layout u))
    (e : Q1.OccurrenceDelivery.Entry) (mem : e ∈ Q1.OccurrenceDelivery.sent (Q1.OccurrenceDelivery.Model.batch u)) :
    Tracked u fit h done q H Y Z e := by
  have found := Q1.OccurrenceDelivery.SourceCall.chooseCell (b := Q1.OccurrenceDelivery.Model.batch u) (l := Q1.OccurrenceDelivery.Model.layout u) (rows := Q1.OccurrenceDelivery.Model.actualRows model0) (x := e)
    (Q1.OccurrenceDelivery.Model.inputRouting (u := u) small part)
    (Q1.OccurrenceDelivery.Model.atSupplied model0 route small) mem
  exact found.elim fun _ located =>
    located.elim fun _ cell => trackCell u fit h done cold post cell

#assert_proof_axioms track
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
