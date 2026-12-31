import EVByteTimed
import EVByteMixed

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 250000
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open Definite

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "visible0" => Definite.Joined model0 p (Exposed u fit h done)
local notation "live0" => Live model0 p
local notation "actor0" => Carrier model0 p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "quiet0" => dormant u fit h done p
local notation "serial0" => serial u fit h done p

local notation "wholeE" => actor0 ⊕ Pulse.Node

open ByteTighten (compatible clipped)
local notation "allSlices" => WireBridge.slice model0 p

/-- The original cut family selects a greatest possible part of the
    enhanced order. Even a comparison outside this downset cannot put
    an incompatible edge into its past-closed family of cuts. -/
theorem realizableOrder {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (a b : wholeE) (hit : ((mixedExtension u fit h done p H Y)).cause a b) :
    (∃ Z : Execution wholeE Nat,
      Consistent (WireBridge.code model0 p H) Z ∧ Z.readsFrom=((WireBridge.run model0 p H Y)).readsFrom ∧
      Z.readValue=((WireBridge.run model0 p H Y)).readValue ∧ Z.coherence=((WireBridge.run model0 p H Y)).coherence ∧
      (∀ i j, ((WireBridge.run model0 p H Y)).cause i j → Z.cause i j) ∧
      (∀ t, _root_.W2.Mask.Past Z (allSlices t) ∧
        Consistent (cutP (WireBridge.code model0 p H) (allSlices t)) (cutY Z (allSlices t))) ∧ Z.cause a b) ↔
    ByteTighten.compatible allSlices a b := by
  constructor
  · rintro ⟨Z,_,_,_,_,_,cuts,edge⟩ t live
    exact (cuts t).1 a b edge live
  intro cmp
  have times : ∀ t, _root_.W2.Mask.Past (WireBridge.run model0 p H Y) (allSlices t) :=
    fun t => (WireBridge.closed fixed0 g t).past
  obtain ⟨ok,rf,rv,co,old,_,_,_,cuts⟩ := ByteTighten.keepSchedule
    (mixedData u fit h done fixed0 g) times (canonicalExecution fixed0 g).cuts
  exact ⟨(ByteTighten.clipped (mixedExtension u fit h done p H Y) allSlices),ok,rf,rv,co,old,cuts,hit,cmp⟩

/-- A single T implements all compatible comparisons at once. -/
theorem scheduled {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) :
    ∃ Z : Execution wholeE Nat, Consistent (WireBridge.code model0 p H) Z ∧
      Z.readsFrom=((WireBridge.run model0 p H Y)).readsFrom ∧ Z.readValue=((WireBridge.run model0 p H Y)).readValue ∧
      Z.coherence=((WireBridge.run model0 p H Y)).coherence ∧
      (∀ i j, ((WireBridge.run model0 p H Y)).cause i j → Z.cause i j) ∧
      (∀ i j, Z.cause i j ↔ ((mixedExtension u fit h done p H Y)).cause i j ∧ ByteTighten.compatible allSlices i j) ∧
      (∀ i, ¬ Named u fit h done p i → ((WireBridge.code model0 p H)).access i = .read →
        Z.cause (Z.readsFrom i) i) ∧
      ∀ t, let s := allSlices t
           let U := cutY Z s
           _root_.W2.Mask.Past Z s ∧ Consistent (cutP (WireBridge.code model0 p H) s) U ∧
           WireBridge.Observed v n t U ∧ Enforces u fit h done p H t (Fuse.dataPart U) ∧
           Definite.Signals v n t U := by
  have times : ∀ t, _root_.W2.Mask.Past (WireBridge.run model0 p H Y) (allSlices t) :=
    fun t => (WireBridge.closed fixed0 g t).past
  obtain ⟨ok,rf,rv,co,old,reads,rule,_,cuts⟩ := ByteTighten.keepSchedule
    (mixedData u fit h done fixed0 g) times (canonicalExecution fixed0 g).cuts
  refine ⟨(ByteTighten.clipped (mixedExtension u fit h done p H Y) allSlices),ok,rf,rv,co,old,rule,reads,?_⟩
  intro t s U
  obtain ⟨past,valid⟩ := cuts t
  refine ⟨past,valid,fun _ _ _ => rfl,?_⟩
  exact (Definite.together u fit h done fixed0 g valid).mp
    (fun i j edge => ⟨edge.1,edge.2.1,old i j edge.2.2⟩)

#assert_proof_axioms realizableOrder
#assert_proof_axioms scheduled
#print axioms scheduled
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
