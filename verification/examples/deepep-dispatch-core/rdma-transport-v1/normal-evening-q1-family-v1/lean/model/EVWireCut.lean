import EVMixCut
import EVPulseTransfer
import EVWireEdges

/-! Prefix theorem on the very same diagram. Masking the full joined
execution equals forming its closure from the masked data run, the actual
shortened word history, and the two restricted bridges. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}

local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "prog" => code z p H
local notation "exec0" => run z p H Y
local notation "atK" => slice z p

theorem closed (fixed0 : OnGraph z) (g : Recorded z p H Y) (k : Nat) :
    Fuse.Closed Y (Pulse.run v n) (publish z p H) (observe z p H)
      (Live z p) (Pulse.live v n) k := by
  rintro (a|w) (b|r) edge hit
  · exact g.past k a b edge hit
  · exact (occurs fixed0 (show publish z p H a r from edge)).2 k hit
  · exact (used (show observe z p H w b from edge)).2 k hit
  · change (Pulse.run v n).cause w r at edge
    have earlier := Pulse.atCut h.words k r hit (Pulse.rd.mpr edge.1)
    change Pulse.live v n k (Pulse.source v r) at earlier
    rw [edge.2] at earlier
    exact earlier

theorem backed (g : Recorded z p H Y) (k : Nat) : _root_.W2.Mask.Backed prog exec0 (atK k) := by
  rintro (e|r)
  · exact (_root_.W2.Mask.exactRestriction g.actual.valid).mp (g.actual.restriction k) e
  · exact Pulse.atCut h.words k r

theorem growsBoth (fixed0 : OnGraph z) (le : k ≤ l) :
    ∀ e, atK k e → atK l e := by
  rintro (e|w)
  · exact grows fixed0 le e
  · change Pulse.live v n k w → Pulse.live v n l w
    exact fun a => ⟨Nat.le_trans a.1 le,a.2⟩

theorem twoCuts (fixed0 : OnGraph z) (le : k ≤ l) :
    maskP (maskP prog (atK l)) (atK k) = maskP prog (atK k) ∧
    maskX (maskX exec0 (atK l)) (atK k) = maskX exec0 (atK k) :=
  _root_.W2.Mask.nested prog exec0 (growsBoth fixed0 le)

def prefixRun (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (k : Nat) :=
  Fuse.execution (maskX Y (Live z p k)) (Pulse.run v k)
    (Fuse.clip (Live z p k) (Pulse.live v n k) (publish z p H))
    (Fuse.clip (Pulse.live v n k) (Live z p k) (observe z p H))

theorem cutEquals (fixed0 : OnGraph z) (g : Recorded z p H Y) (le : k ≤ n) :
    maskX exec0 (atK k) = prefixRun z p H Y k := by
  have eq := (closed fixed0 g k).split
  rw [Pulse.trim h.words le] at eq
  exact eq

theorem topEvents (g : Recorded z p H Y) (k : Nat) :
    (∀ e, atK n e → atK k e) ↔ n ≤ k := by
  constructor
  · intro all
    exact (g.full k).mp (fun e => all (.inl e) ((g.full n).mpr (Nat.le_refl n) e))
  intro le
  rintro (e|r) hit
  · exact (g.full k).mpr le e
  · change Pulse.live v n n r at hit
    exact (show Pulse.live v n k r from ⟨Nat.le_trans hit.1 le,hit.2⟩)

#assert_proof_axioms closed
#assert_proof_axioms backed
#assert_proof_axioms growsBoth
#assert_proof_axioms twoCuts
#assert_proof_axioms cutEquals
#assert_proof_axioms topEvents
#print axioms cutEquals
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
