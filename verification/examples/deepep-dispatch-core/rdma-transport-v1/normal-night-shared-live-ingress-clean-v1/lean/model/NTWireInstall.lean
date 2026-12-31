import NTWireKeep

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

/-- Changing one unnamed read never changes the control trace, even
    with the entire past-compatible strengthened causal relation fixed. -/
theorem windowInstall {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {r w : E0} (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access r = .read)
    (qr : quiet0 r) (early : ByteTighten.Early (WireBridge.code md0 p H) num0 cal0 r w) :
    ∃ T : Execution E0 Nat,
      (Windowed u fit h done p H) T ∧ T.cause=(ByteTighten.clipped (mixedExtension u fit h done p H Y) cal0).cause ∧
      T.coherence=((WireBridge.run md0 p H Y)).coherence ∧ (∀ i j, ((WireBridge.run md0 p H Y)).cause i j → T.cause i j) ∧
      T.readsFrom r=w ∧ T.readValue r=((WireBridge.code md0 p H)).writeValue w ∧ T.readsFrom r≠((WireBridge.run md0 p H Y)).readsFrom r ∧
      ∀ i, i≠r → T.readsFrom i=((WireBridge.run md0 p H Y)).readsFrom i ∧ T.readValue i=((WireBridge.run md0 p H Y)).readValue i := by
  obtain ⟨live,rd0⟩ := _root_.W2.Mask.rd.mp rd
  have past : ∀ t, _root_.W2.Mask.Past (WireBridge.run md0 p H Y) (cal0 t) :=
    fun t => (WireBridge.closed fixed0 g t).past
  have plain : ¬ ((WireBridge.code md0 p H)).acquire r :=
    fun hq => (Definite.mixedInert u fit h done fixed0 g k r rd qr).1 ⟨live,hq⟩
  obtain ⟨sched,eq,co,rf,rv,ne,other⟩ := ByteTighten.install
    (mixedData u fit h done fixed0 g) past (canonicalExecution fixed0 g).cuts qr rd0 plain early
  let T := ByteTighten.redirect (WireBridge.code md0 p H) (ByteTighten.clipped (mixedExtension u fit h done p H Y) cal0) r w
  have old : ∀ i j, ((WireBridge.run md0 p H Y)).cause i j → T.cause i j :=
    fun _ _ edge => ⟨ByteTighten.old edge,ByteTighten.compatibleCause past edge⟩
  refine ⟨T,windowFromClock u fit h done fixed0 g sched old ?_,eq,co,old,rf,rv,ne,other⟩
  intro j
  exact (other (.inr j) (by intro same; subst r; exact qr True.intro)).2

#assert_proof_axioms windowInstall

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
