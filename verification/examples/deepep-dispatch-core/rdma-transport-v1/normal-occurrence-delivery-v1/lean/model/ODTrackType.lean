import ODPublic
import ODJoinIndex

/-! Select the reference once per posting. An input occurrence fixes
    one list offset, one ledger visit and the same native writer at all
    completed cuts of the selected reference. -/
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

/-- The offset i indexes the flattened receiver ledger. The output
    number indexes a single destination and reader. Both refer to x. -/
def Tracked (q : Posting v) (H : Checks q → (model0).source.g.E)
    (Y : Execution (Carrier model0 q) Nat) (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat)
    (e : Q1.OccurrenceDelivery.Entry) : Prop :=
  ∃ i : Nat, ∃ r : Q1.OccurrenceDelivery.Row, ∃ d, ∃ x : Visit v d m,
    r.key = ((d,x.row.r),originKey x) ∧
    (Output.keys B d x.row.r)[number x]? = some (originKey x) ∧ RowAt model0 q H Y x ∧
    ∀ k, m ≤ k →
      Q1.OccurrenceDelivery.SourceCall.Cell (Q1.OccurrenceDelivery.Model.layout u) (referenceRows u fit h done q Z k) e i r ∧
      sampleReference u fit h done q Z k d x.row = r ∧
      ∀ f : F, EveningC.Read
        (_root_.W2.Mask.program (WireBridge.code model0 q H) (WireBridge.slice model0 q k))
        (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k))
        (hostNode (q := q) u fit h done x.row f) (.inl (emitter model0 q x f))
        (observedValue u fit h done x.row f)

#assert_proof_axioms Tracked
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
