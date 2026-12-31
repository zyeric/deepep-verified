import NTWireStart

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
set_option maxRecDepth 65536
set_option maxHeartbeats 200000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "md0" => W2.Rise.model u fit h done
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "E0" => Carrier md0 p ⊕ Pulse.Node

local notation "cal0" => WireBridge.slice md0 p
local notation "quiet0" => mixedQuiet u fit h done p
local notation "num0" => mixedSerial u fit h done p

theorem windowReference {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y) :
    (Windowed u fit h done p H) (ByteTighten.clipped (mixedExtension u fit h done p H Y) cal0) := by
  have past : ∀ t, _root_.W2.Mask.Past (WireBridge.run md0 p H Y) (cal0 t) :=
    fun t => (WireBridge.closed fixed0 g t).past
  have sched := ByteTighten.clipValid (mixedData u fit h done fixed0 g) past (canonicalExecution fixed0 g).cuts
  exact windowFromClock u fit h done fixed0 g sched
    (fun _ _ edge => ⟨ByteTighten.old edge,ByteTighten.compatibleCause past edge⟩) (fun _ => rfl)

#assert_proof_axioms windowReference

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
