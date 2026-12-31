import ODObservedKeys
import ODProjectionFold
import ODTrackType

/-!
Scan exactly the native rows in the receiver ledger. Indices and weights
come from the selected execution. The receiver enumerator does not
consult sent, Q1.OccurrenceDelivery.encode, expected or the per-token reference fields.
-/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
open Q1.OccurrenceDelivery.Ledger (domainRows)
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v t : Pair.Trace B} {m n k : Nat} {d : D} {q : Posting t}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "model0" => W2.Rise.model u fit h done
variable {H : Checks q → (W2.Rise.model u fit h done).source.g.E}
    {Y : Execution (Carrier (W2.Rise.model u fit h done) q) Nat}
    {Z : Execution (Carrier (W2.Rise.model u fit h done) q ⊕ Pulse.Node) Nat}

/-- A row's native output number is already fixed before selecting a
lifetime witness. This definition reads the host node for that row. -/
def ledgerLoad (q : Posting t) (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat)
    (k : Nat) (a : Direct.Row t d m) (f : F) : Q1.OccurrenceDelivery.ByteView.Load :=
  ⟨tensorCell (d,a.r) (a.item.row B d a.r) f,
   (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k)).readValue
     (hostNode (q := q) u fit h done a f)⟩

theorem ledgerVisit (x : Visit t d m) (f : F) :
    ledgerLoad u fit h done q Z k x.row f = tensorLoad u fit h done q Z k x f := rfl

def observed (q : Posting t) (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat)
    (k : Nat) : List Q1.OccurrenceDelivery.SourceCall.View :=
  (List.finRange 2).flatMap fun d =>
    (domainRows h.cold d m).flatMap fun a =>
      Q1.OccurrenceDelivery.SourceCall.scan (fun i => ledgerLoad u fit h done q Z k a (.idx i))
           (fun i => ledgerLoad u fit h done q Z k a (.weight i))

/-- This equality tracks the exact iteration order including equal entries.
Only the subsequent comparison with sent uses permutation. -/
theorem observed_eq (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    (small : Q1.OccurrenceDelivery.Fits (Q1.OccurrenceDelivery.Model.layout u)) :
    observed u fit h done q Z k = (Q1.OccurrenceDelivery.received (referenceRows u fit h done q Z k)).map Q1.OccurrenceDelivery.SourceCall.project := by
  refine Q1.OccurrenceDelivery.SourceCall.scanLedger (α := fun z => Direct.Row t z m) (fun z => domainRows h.cold z m)
    (sampleReference u fit h done q Z k) (fun z a => a.item.row B z a.r)
    (fun _ a i => ledgerLoad u fit h done q Z k a (.idx i))
    (fun _ a i => ledgerLoad u fit h done q Z k a (.weight i)) ?_
  intro z a i
  obtain ⟨clk,line⟩ := Q1.Progress.Output.line h.cold a.actual
  let x : Visit t z m := ⟨a,clk,line⟩
  have vis : VisibleAt u fit h done q H Z k x (sampleReference u fit h done q Z k z a) :=
    visibleAt u fit h done ref bound small x rfl
  exact vis.decoded i

/-- All visits, including those with invalid lanes, carry positive
evidence of successful decoding, active reads and the writer criterion. -/
structure ObservedCut (q : Posting t) (H : Checks q → (model0).source.g.E)
    (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat) (k : Nat) : Prop where
  delivery : Q1.OccurrenceDelivery.Delivery (Q1.OccurrenceDelivery.Model.batch u) (Q1.OccurrenceDelivery.Model.layout u) (referenceRows u fit h done q Z k)
  order : observed u fit h done q Z k = (Q1.OccurrenceDelivery.received (referenceRows u fit h done q Z k)).map Q1.OccurrenceDelivery.SourceCall.project
  matched : Q1.OccurrenceDelivery.SourceCall.Matched (Q1.OccurrenceDelivery.Model.batch u) (Q1.OccurrenceDelivery.Model.layout u) (observed u fit h done q Z k)
  reads : ∀ {d : D} (x : Visit t d m),
    VisibleAt u fit h done q H Z k x (sampleReference u fit h done q Z k d x.row) ∧
    WriterAt u fit h done q Z k x

theorem observeCut (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    (small : Q1.OccurrenceDelivery.Fits (Q1.OccurrenceDelivery.Model.layout u))
    (proof : Q1.OccurrenceDelivery.Delivery (Q1.OccurrenceDelivery.Model.batch u) (Q1.OccurrenceDelivery.Model.layout u) (referenceRows u fit h done q Z k)) :
    ObservedCut u fit h done q H Z k := by
  have order := observed_eq u fit h done ref bound small
  refine ⟨proof,order,Q1.OccurrenceDelivery.SourceCall.compareViews order proof,?_⟩
  intro _ x
  exact ⟨visibleAt u fit h done ref bound small x rfl,writerAt u fit h done ref bound x⟩

/-- The ledger offset, row and native visit are chosen before the cut.
The two loads come from that very visit, at the original TopK lane. -/
def ObservedEntry (q : Posting t) (H : Checks q → (model0).source.g.E)
    (Y : Execution (Carrier model0 q) Nat) (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat)
    (e : Q1.OccurrenceDelivery.Entry) : Prop :=
  ∃ i : Nat, ∃ r : Q1.OccurrenceDelivery.Row, ∃ d, ∃ x : Visit t d m,
    RowAt model0 q H Y x ∧
    ∀ k, m ≤ k →
      Q1.OccurrenceDelivery.SourceCall.Cell (Q1.OccurrenceDelivery.Model.layout u) (referenceRows u fit h done q Z k) e i r ∧
      VisibleAt u fit h done q H Z k x r ∧ WriterAt u fit h done q Z k x ∧
      Q1.OccurrenceDelivery.SourceCall.inspectPair (tensorLoad u fit h done q Z k x (.idx e.pos))
        (tensorLoad u fit h done q Z k x (.weight e.pos)) = some (Q1.OccurrenceDelivery.SourceCall.project (Q1.OccurrenceDelivery.encode (Q1.OccurrenceDelivery.Model.layout u) e))

theorem observeEntry (small : Q1.OccurrenceDelivery.Fits (Q1.OccurrenceDelivery.Model.layout u)) (ref : Reference u fit h done same cold q H Y Z)
    {e : Q1.OccurrenceDelivery.Entry} (track : Tracked u fit h done q H Y Z e) :
    ObservedEntry u fit h done q H Y Z e := by
  obtain ⟨i,r,d,x,key,_,atRow,cuts⟩ := track
  refine ⟨i,r,d,x,atRow,?_⟩
  intro k bound
  obtain ⟨cell,sampled,_⟩ := cuts k bound
  have vis := visibleAt u fit h done ref bound small x sampled
  refine ⟨cell,vis,writerAt u fit h done ref bound x,?_⟩
  have dst : r.dst = (d,x.row.r) := congrArg Prod.fst key
  apply Q1.OccurrenceDelivery.SourceCall.exactPosition (j := number x) cell
  rw [dst]
  exact vis.decoded e.pos

#assert_proof_axioms ledgerLoad
#assert_proof_axioms ledgerVisit
#assert_proof_axioms observed
#assert_proof_axioms observed_eq
#assert_proof_axioms ObservedCut
#assert_proof_axioms observeCut
#assert_proof_axioms ObservedEntry
#assert_proof_axioms observeEntry
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
