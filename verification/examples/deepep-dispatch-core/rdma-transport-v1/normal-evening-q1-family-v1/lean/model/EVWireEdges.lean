import EVControl
import AMJoinRecorded

/-! A single disjoint union with all native version-word events. The
interfaces below use the trace, ticket, branch and cut, never Y.cause.
Only strict version writes contribute releases. No first-matching-batch
rule is used to guess the actual source of a later receive. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Program Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open N9.CoordinatorWindow.Projected (activeLane)
open Entrance Channel FieldOrder Join
open W2.Full (Op)
open Pulse (Node Writes Reads)
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}
    {z : Supplied u fit h done} {p : Posting v}
    {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}

abbrev giveAt (c d : D) (s : S) (applyAt : Nat) := Node.put c (.credit d s) (applyAt+1)
abbrev takeAt (c d : D) (s : S) (read : Nat) := Node.get c (.credit d s) read (activeLane d)
abbrev postAt (c d : D) (r : R) (tick : Nat) := Node.put c (.nvlTail d r) (tick+1)
abbrev seenAt (c d : D) (r : R) (read : Nat) := Node.get c (.nvlTail d r) read 0

/-- The old credit consumer has finished inspecting a ticket before the
applied prefix clears it. Report and landing are separate version events.
A row may be covered by a later published endpoint. -/
inductive SendsTo (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E) :
    Carrier z p → Node → Prop where
  | grant {x : Checks p} {c d s r q j}
      (named : CheckKey x d c s r q)
      (paid : q < Pulse.number v (.put c (.credit d s) j)) :
      SendsTo z p H (.inr x) (.put c (.credit d s) j)
  | report {x : Checks p} {c d s r q j}
      (named : CheckKey x d c s r q)
      (crossed : Extra.Fifo.Cross (Extra.Fifo.report (v.channel c) d s r) j q) :
      SendsTo z p H (.inr x) (.put c (.report d r s) (j+1))
  | land {x : Checks p} {c d s r q j}
      (named : CheckKey x d c s r q)
      (crossed : Extra.Fifo.Cross (Extra.Fifo.landed (v.channel c) d s) j q) :
      SendsTo z p H (.inl (H x)) (.put c (.published d s) (j+1))
  | tail {d : D} (x : Visit v d n) {tick}
      (covered : x.row.item.point.index <
        Pulse.number v (postAt x.row.item.point.channel d x.row.r tick)) :
      SendsTo z p H (node z p x .publish) (postAt x.row.item.point.channel d x.row.r tick)
  | head {d : D} (x : Visit v d n) {j}
      (freed : x.row.item.point.index <
        Pulse.number v (.put x.row.item.point.channel (.nvlHead d x.row.r) j)) :
      SendsTo z p H (node z p x .finish)
        (.put x.row.item.point.channel (.nvlHead d x.row.r) j)

/-- A cached credit is used by the warp's *last* request up to the actual
reservation, not necessarily a request at the reservation tick. -/
inductive UsedAt (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E) :
    Node → Carrier z p → Prop where
  | reserve {y : Checks p} {c d s r q t pack read}
      (named : CheckKey y d c s r q) (wrapped : 4 ≤ q)
      (res : EveningC.Reuse.Reserved v d n c s q t pack)
      (sample : CreditBridge.Sampled (v.channel c) d s (Input.warp t) read
        (Native.cache (v.channel c) d s t (pack+1)))
      (atMost : read ≤ pack)
      (last : ∀ b, read < b → b ≤ pack → ¬ CreditBridge.Request (v.channel c) d s (Input.warp t) b)
      (room : q < Native.cache (v.channel c) d s t (pack+1) + 4) :
      UsedAt z p H (takeAt c d s read) (.inl (H y))
  | room {d : D} (x : Visit v d n) (a : CommVerify.DeepEP.Normal.Use)
      {c : D} {r : R} {read : Nat}
      (chan : x.row.item.point.channel = c) (port : x.row.r = r)
      (wrapped : 4 ≤ x.row.item.point.index)
      (earlier : read < x.clock.copy)
      (log : (v.channel c).event d r read =
        some (.readNvlHead ((v.channel c).owner d r x.clock.copy).nvlHead))
      (last : ∀ k m, read < k → k < x.clock.copy →
        (v.channel c).event d r k ≠ some (.readNvlHead m))
      (space : x.row.item.point.index < 4 + ((v.channel c).owner d r x.clock.copy).nvlHead) :
      UsedAt z p H (.get c (.nvlHead d r) read 0) (node z p x (.put a))
  | consume {d : D} (x : Visit v d n) :
      UsedAt z p H (seenAt x.row.item.point.channel d x.row.r x.clock.read) (node z p x .consume)
  | send {y : Checks p} {c d s r q send land i close report}
      (named : CheckKey y d c s r q)
      (actual : Native.Joint.Readout (v.channel c) d s r q n send land i close report) :
      UsedAt z p H (.get c (.ready d s) send 0) (.inl (H y))

/-- The cut tests refer to the single native and data calendars. -/
def publish (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (a : Carrier z p) (w : Node) :=
  Writes v n w ∧ Live z p (Pulse.clock w) a ∧ SendsTo z p H a w

def observe (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (r : Node) (b : Carrier z p) :=
  Reads v n r ∧ (∀ k, Live z p k b → Pulse.clock r ≤ k) ∧ UsedAt z p H r b

noncomputable abbrev base (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E) :=
  added z p (Join.guarded u h.cold p n) H

noncomputable def code (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E) :=
  Fuse.program (base z p H) (Pulse.code v n) (publish z p H) (observe z p H)

def run (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) :=
  Fuse.execution Y (Pulse.run v n) (publish z p H) (observe z p H)

def slice (z : Supplied u fit h done) (p : Posting v) :=
  Fuse.live (Live z p) (Pulse.live v n)

theorem occurs (fixed0 : OnGraph z) {a w} (pub : publish z p H a w) :
    (Pulse.code v n).access w = .write ∧ ∀ k, Pulse.live v n k w → Live z p k a :=
  ⟨Pulse.wr.mpr pub.1,fun _ yes => grows fixed0 yes.1 a pub.2.1⟩

theorem used {r b} (obs : observe z p H r b) :
    (Pulse.code v n).access r = .read ∧ ∀ k, Live z p k b → Pulse.live v n k r :=
  ⟨Pulse.rd.mpr obs.1,fun k yes => ⟨obs.2.1 k yes,.inr obs.1⟩⟩

#assert_proof_axioms occurs
#assert_proof_axioms used
#print axioms occurs
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
