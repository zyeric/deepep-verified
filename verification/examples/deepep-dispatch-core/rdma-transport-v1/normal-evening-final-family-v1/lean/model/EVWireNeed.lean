import EVWireProjectAt

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open Pulse (Node)
open WireBridge
set_option maxRecDepth 65536
set_option maxHeartbeats 640000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done} {p : Posting v}
    {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {T : Execution (Carrier z p ⊕ Node) Nat}

local notation "mp0" => _root_.W2.Mask.program
local notation "mx0" => _root_.W2.Mask.execution
local notation "cp" => mp0 (WireBridge.code z p H) (slice z p k)
local notation "cx" => mx0 (WireBridge.run z p H Y) (slice z p k)
local notation "dx" => mx0 Y (Live z p k)

/-- Each required control edge names one version, reconstructed from the
trace ledger. It imposes no equation on the observed value or RF in T. -/
def Signals (v : Pair.Trace B) (n k : Nat) {A : Type} (T : Execution (A ⊕ Node) Nat) :=
  ∀ r, Pulse.Reads v n r → Pulse.clock r ≤ k → T.cause (.inr (Pulse.source v r)) (.inr r)

theorem seenSignals (ok : Consistent cp T) (observed : Observed v n k T) : Signals v n k T :=
  fun r rd time => ((restoreAt rd time ok).mpr (observed r rd time)).earlier

theorem wireNeed (fixed0 : OnGraph z) (g : Recorded z p H Y) (ok : Consistent cp T) :
    (∀ a b, (cx).cause a b → T.cause a b) ↔
      (∀ a b, (dx).cause a b → (Fuse.dataPart T).cause a b) ∧ Signals v n k T := by
  constructor
  · intro all
    refine ⟨fun a b e => all _ _ ⟨e.1,e.2.1,Fuse.Path.one e.2.2⟩,?_⟩
    intro r rd time
    have live : Pulse.live v n k r := ⟨time,.inr rd⟩
    have prev := Pulse.atCut h.words k r live (Pulse.rd.mpr rd)
    exact all _ _ ⟨prev,live,Fuse.Path.one (show (Pulse.run v n).cause (Pulse.source v r) r
      from ⟨rd,rfl⟩)⟩
  rintro ⟨data0,ctrl⟩ a b edge
  have path := ((WireBridge.closed fixed0 g k).path a b).mp edge
  apply Fuse.Path.least path T.cause
  · rintro (x|w) (y|r) step
    · exact data0 x y step
    · exact ok.programOrderCausal step
    · exact ok.programOrderCausal step
    obtain ⟨_,visible,rd,rf⟩ := step
    rw [← rf]
    exact ctrl r rd visible.1
  exact fun _ _ _ => ok.causeTrans

#assert_proof_axioms seenSignals
#assert_proof_axioms wireNeed
#print axioms wireNeed
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
