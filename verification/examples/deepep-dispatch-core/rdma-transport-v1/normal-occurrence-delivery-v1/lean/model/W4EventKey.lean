import ODPublic

/-! For a fixed active slice, query the actual output read-from edge
    by a domain/reader/row/field key, or locate the same visit by one
    of its two distinct four-slot queues. No equality of data is used.
    These are ledger and event keys, not observed packet headers. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence.W4EventKey
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

variable {B : Launch} {v t : Pair.Trace B} {m n k : Nat} {d : D} {q : Posting t}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "model0" => W2.Rise.model u fit h done
variable {H : Checks q → (W2.Rise.model u fit h done).source.g.E}
    {Y : Execution (Carrier (W2.Rise.model u fit h done) q) Nat}
    {Z : Execution (Carrier (W2.Rise.model u fit h done) q ⊕ Pulse.Node) Nat}

/-- The actual emitter is determined by a dense native output row and field.
    No input provenance or preselected read-from equality is a hypothesis. -/
theorem outputWriter (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    {d' : D} (x : Visit t d m) (y : Visit t d' m) (f b : F) :
    (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k)).readsFrom
      (hostNode (q := q) u fit h done x.row f) = .inl (emitter model0 q y b) ↔
        d = d' ∧ x.row.r = y.row.r ∧ number x = number y ∧ f = b := by
  rw [sourceIdentity u fit h done ref bound x y f b]
  constructor
  · rintro ⟨dd,rr,keys,fb⟩
    subst d'
    have id := sameVisit x y rr (.inl keys)
    subst y
    exact ⟨rfl,rfl,rfl,fb⟩
  · rintro ⟨dd,rr,rows,fb⟩
    subst d'
    have id := sameVisit x y rr (.inr rows)
    subst y
    exact ⟨rfl,rfl,rfl,fb⟩

/-- The input queue is per channel and source. Its absolute ticket belongs
    to the filtered source stream and is independent of the merged index. -/
theorem byInput (x y : Visit t d m) (rank : x.row.r = y.row.r)
    (ch : x.row.item.point.channel = y.row.item.point.channel)
    (src : x.row.item.source = y.row.item.source)
    (ticket : Output.address x.row.item.ticket = Output.address y.row.item.ticket) :
    x = y := by
  have ya := y.row.actual
  rw [← rank] at ya
  have eq := (Output.inputAddress x.row.actual ya ch src).mp ticket
  exact sameVisit x y rank (.inl (congrArg (Output.Item.key B) eq))

/-- The merged queue is per channel and reader. Source is recoverable
    from the actual copy, so it is not supplied in this key. -/
theorem byMerged (x y : Visit t d m) (rank : x.row.r = y.row.r)
    (ch : x.row.item.point.channel = y.row.item.point.channel)
    (ticket : Output.address x.row.item.point.index = Output.address y.row.item.point.index) :
    x = y := by
  have ya := y.row.actual
  rw [← rank] at ya
  have eq := (Output.outputAddress x.row.actual ya ch).mp ticket
  exact sameVisit x y rank (.inl (congrArg (Output.Item.key B) eq))

theorem outputWriterByInput (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    {d' : D} (x : Visit t d m) (y : Visit t d' m) (f b : F) :
    (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k)).readsFrom
      (hostNode (q := q) u fit h done x.row f) = .inl (emitter model0 q y b) ↔
        d = d' ∧ x.row.r = y.row.r ∧
        x.row.item.point.channel = y.row.item.point.channel ∧
        x.row.item.source = y.row.item.source ∧
        Output.address x.row.item.ticket = Output.address y.row.item.ticket ∧ f = b := by
  rw [outputWriter u fit h done ref bound x y f b]
  constructor
  · rintro ⟨dd,rr,rows,fb⟩
    subst d'
    have id := sameVisit x y rr (.inr rows)
    subst y
    exact ⟨rfl,rfl,rfl,rfl,rfl,fb⟩
  · rintro ⟨dd,rr,ch,src,ticket,fb⟩
    subst d'
    have id := byInput x y rr ch src ticket
    subst y
    exact ⟨rfl,rfl,rfl,fb⟩

theorem outputWriterByMerged (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    {d' : D} (x : Visit t d m) (y : Visit t d' m) (f b : F) :
    (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k)).readsFrom
      (hostNode (q := q) u fit h done x.row f) = .inl (emitter model0 q y b) ↔
        d = d' ∧ x.row.r = y.row.r ∧
        x.row.item.point.channel = y.row.item.point.channel ∧
        Output.address x.row.item.point.index = Output.address y.row.item.point.index ∧
        f = b := by
  rw [outputWriter u fit h done ref bound x y f b]
  constructor
  · rintro ⟨dd,rr,rows,fb⟩
    subst d'
    have id := sameVisit x y rr (.inr rows)
    subst y
    exact ⟨rfl,rfl,rfl,rfl,fb⟩
  · rintro ⟨dd,rr,ch,ticket,fb⟩
    subst d'
    have id := byMerged x y rr ch ticket
    subst y
    exact ⟨rfl,rfl,rfl,fb⟩

/-- This is stability of the host read's writer at two active cuts of the
    same Z. It does not transport all causes or arbitrary device reads. -/
theorem stable (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    {l : Nat} (later : m ≤ l) (x : Visit t d m) (f : F) :
    (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k)).readsFrom
      (hostNode (q := q) u fit h done x.row f) =
    (_root_.W2.Mask.execution Z (WireBridge.slice model0 q l)).readsFrom
      (hostNode (q := q) u fit h done x.row f) :=
  (hostRead u fit h done ref bound x f).source.trans
    (hostRead u fit h done ref later x f).source.symm

theorem wrongTurn (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    {d' : D} (x : Visit t d m) (y : Visit t d' m) (f b : F)
    (diff : x.row.item.point.index / 4 ≠ y.row.item.point.index / 4) :
    (_root_.W2.Mask.execution Z (WireBridge.slice model0 q k)).readsFrom
      (hostNode (q := q) u fit h done x.row f) ≠ .inl (emitter model0 q y b) := by
  intro bad
  have pair := ((outputWriterByMerged u fit h done ref bound x y f b).mp bad).2.2.2.1
  exact diff (congrArg Prod.snd pair)

#assert_proof_axioms outputWriter
#assert_proof_axioms byInput
#assert_proof_axioms byMerged
#assert_proof_axioms outputWriterByInput
#assert_proof_axioms outputWriterByMerged
#assert_proof_axioms stable
#assert_proof_axioms wrongTurn
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence.W4EventKey
