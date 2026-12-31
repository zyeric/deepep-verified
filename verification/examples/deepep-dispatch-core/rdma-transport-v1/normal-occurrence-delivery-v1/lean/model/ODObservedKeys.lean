import ODFieldAddress
import ODObservedRow
import W4EventKey

/-!
Each output word has a first byte relative to a particular destination
tensor. This encoding is injective over the five output field families.
For visits on a single active reference, this lets us ask for the
read-from edge by byte address or by either of the two queue keys.
-/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
open Q1.OccurrenceDelivery (Dest)
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

theorem tensorEq {z z' : Dest} {j j' : Nat} {f b : F} :
    tensorCell z j f = tensorCell z' j' b ↔ z = z' ∧ j = j' ∧ f = b :=
  Q1.OccurrenceDelivery.SourceCall.FieldAddress.injective (cell := tensorCell)
    ⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

variable {B : Launch} {v t : Pair.Trace B} {m n k : Nat} {d d' : D} {q : Posting t}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "model0" => W2.Rise.model u fit h done
variable {H : Checks q → (W2.Rise.model u fit h done).source.g.E}
    {Y : Execution (Carrier (W2.Rise.model u fit h done) q) Nat}
    {Z : Execution (Carrier (W2.Rise.model u fit h done) q ⊕ Pulse.Node) Nat}

theorem writerByAddress (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    (x : Visit t d m) (y : Visit t d' m) (f b : F) :
    (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k)).readsFrom
      (hostNode (q := q) u fit h done x.row f) = .inl (emitter model0 q y b) ↔
        (tensorLoad u fit h done q Z k x f).addr = tensorCell (d',y.row.r) (number y) b := by
  rw [W4EventKey.outputWriter u fit h done ref bound x y f b]
  change _ ↔ tensorCell (d,x.row.r) (number x) f = tensorCell (d',y.row.r) (number y) b
  rw [tensorEq,Prod.mk.injEq,and_assoc]

/-- Candidates are native emitters in this posting. The input queue
key is per source and channel. The merged key is per channel and reader.
Each address in those keys carries both a slot and a generation. -/
structure WriterAt (q : Posting t) (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat)
    (k : Nat) (x : Visit t d m) : Prop where
  writer : ∀ {d' : D} (y : Visit t d' m) (f b : F),
    (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k)).readsFrom
      (hostNode (q := q) u fit h done x.row f) = .inl (emitter model0 q y b) ↔
        (tensorLoad u fit h done q Z k x f).addr = tensorCell (d',y.row.r) (number y) b
  input : ∀ {d' : D} (y : Visit t d' m) (f b : F),
    (tensorLoad u fit h done q Z k x f).addr = tensorCell (d',y.row.r) (number y) b ↔
      d = d' ∧ x.row.r = y.row.r ∧
      x.row.item.point.channel = y.row.item.point.channel ∧
      x.row.item.source = y.row.item.source ∧
      Output.address x.row.item.ticket = Output.address y.row.item.ticket ∧ f = b
  merged : ∀ {d' : D} (y : Visit t d' m) (f b : F),
    (tensorLoad u fit h done q Z k x f).addr = tensorCell (d',y.row.r) (number y) b ↔
      d = d' ∧ x.row.r = y.row.r ∧
      x.row.item.point.channel = y.row.item.point.channel ∧
      Output.address x.row.item.point.index = Output.address y.row.item.point.index ∧ f = b
  stable : ∀ l, m ≤ l → ∀ f : F,
    (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k)).readsFrom
      (hostNode (q := q) u fit h done x.row f) =
    (_root_.W2.Mask.execution Z (WireBridge.slice model0 q l)).readsFrom
      (hostNode (q := q) u fit h done x.row f)

theorem writerAt (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    (x : Visit t d m) : WriterAt u fit h done q Z k x := by
  refine ⟨fun {_} y f b => writerByAddress u fit h done ref bound x y f b,?_,?_,?_⟩
  · intro _ y f b
    exact (writerByAddress u fit h done ref bound x y f b).symm.trans
      (W4EventKey.outputWriterByInput u fit h done ref bound x y f b)
  · intro _ y f b
    exact (writerByAddress u fit h done ref bound x y f b).symm.trans
      (W4EventKey.outputWriterByMerged u fit h done ref bound x y f b)
  · intro l later f
    exact W4EventKey.stable u fit h done ref bound later x f

#assert_proof_axioms tensorEq
#assert_proof_axioms writerByAddress
#assert_proof_axioms WriterAt
#assert_proof_axioms writerAt
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
