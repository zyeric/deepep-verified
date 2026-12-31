import NTChoice
import EVByteScheduled

/-! The original mixed execution, its original cuts, and one all-cut comparison. -/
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

/-- A candidate is checked without asking for its RF or values to
    coincide with any reference run. One candidate for all slices. -/
def Windowed (q : Posting v) (H : Checks q → (md0).source.g.E)
    (T : Execution (Carrier md0 q ⊕ Pulse.Node) Nat) : Prop :=
  ByteTighten.Scheduled (WireBridge.code md0 q H) (mixedQuiet u fit h done q)
    (mixedSerial u fit h done q) (WireBridge.slice md0 q) T ∧
  ∀ k, let U := cutY T (WireBridge.slice md0 q k)
       WireBridge.Observed v n k U ∧ Enforces u fit h done q H k (Fuse.dataPart U) ∧
       Definite.Signals v n k U

local notation "E0" => Carrier md0 p ⊕ Pulse.Node

local notation "cal0" => WireBridge.slice md0 p
local notation "quiet0" => mixedQuiet u fit h done p
local notation "num0" => mixedSerial u fit h done p

theorem windowFromClock {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {T : Execution E0 Nat} (sched : ByteTighten.Scheduled (WireBridge.code md0 p H) quiet0 num0 cal0 T)
    (old : ∀ i j, ((WireBridge.run md0 p H Y)).cause i j → T.cause i j)
    (ledger : ∀ r, T.readValue (.inr r) = ((WireBridge.run md0 p H Y)).readValue (.inr r)) :
    (Windowed u fit h done p H) T := by
  refine ⟨sched,?_⟩
  intro t U
  refine ⟨fun r _ _ => ledger r,?_⟩
  exact (Definite.together u fit h done fixed0 g (sched.cuts t)).mp
    (fun i j edge => ⟨edge.1,edge.2.1,old i j edge.2.2⟩)

#assert_proof_axioms windowFromClock

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
