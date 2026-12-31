import NTWireInstall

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

/-- All possible sources of an active mixed read. The RHS is stated
    using the fixed program, original slices and the one reference. -/
theorem windowIff {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {r : E0} (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access r = .read) (w : E0) :
    (∃ T, (Windowed u fit h done p H) T ∧ T.readsFrom r=w) ↔
      w=((WireBridge.run md0 p H Y)).readsFrom r ∨ (quiet0 r ∧ ByteTighten.Early (WireBridge.code md0 p H) num0 cal0 r w) := by
  constructor
  · rintro ⟨T,wt,rfl⟩
    by_cases named : Named u fit h done p r
    · exact .inl (Definite.namedRead u fit h done fixed0 g (wt.1.cuts k)
        (wt.2 k).2.1 (wt.2 k).1 r rd named)
    exact (ByteTighten.alternatives (mixedData u fit h done fixed0 g)
      (canonicalExecution fixed0 g).cuts wt.1 named (_root_.W2.Mask.rd.mp rd).2).imp_right
        (fun early => ⟨named,early⟩)
  rintro (rfl|⟨qr,early⟩)
  · exact ⟨_,windowReference u fit h done fixed0 g,rfl⟩
  obtain ⟨T,ok,_,_,_,rf,_⟩ := windowInstall u fit h done fixed0 g rd qr early
  exact ⟨T,ok,rf⟩

#assert_proof_axioms windowIff

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
