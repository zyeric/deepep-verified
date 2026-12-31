import EVByteMixedData
import EVByteSparse

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open Definite
open Pulse (Node)
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "actor0" => Carrier model0 p
local notation "mp0" => _root_.W2.Mask.program
local notation "mx0" => _root_.W2.Mask.execution

/-- Extend once on the full mixed graph before any cut is selected. -/
noncomputable def mixedExtension (p : Posting v) (H : Checks p → (model0).source.g.E)
    (Y : Execution (Carrier model0 p) Nat) : Execution (Carrier model0 p ⊕ Node) Nat :=
  ByteTighten.extend (WireBridge.code model0 p H) (WireBridge.run model0 p H Y)
    (mixedQuiet u fit h done p) (mixedSerial u fit h done p)

local notation "slice0" => WireBridge.slice model0 p

local notation "live0" => Live model0 p

theorem mixedLocal {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (k : Nat) (i j : actor0)
    (step : ByteTighten.Local (mp0 (WireBridge.base model0 p H) (live0 k))
      (dormant u fit h done p) (serial u fit h done p) i j) :
    (mx0 (mixedExtension u fit h done p H Y) (slice0 k)).cause (.inl i) (.inl j) := by
  obtain ⟨left,right,raw⟩ := ByteTighten.localAt.mp step
  exact ⟨left,right,.inl ⟨raw.left,raw.right,congrArg Sum.inl raw.addr,
    raw.first,raw.last,raw.order⟩⟩

theorem mixedWitnessAt {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (k : Nat) :
    let U := mx0 (mixedExtension u fit h done p H Y) (slice0 k)
    Consistent (mp0 (WireBridge.code model0 p H) (slice0 k)) U ∧ WireBridge.Observed v n k U ∧
      Neighbors u fit h done p H k (Fuse.dataPart U) := by
  intro U
  have old := canonicalExecution fixed0 g
  have dat := mixedData u fit h done fixed0 g
  have ok : Consistent (mp0 (WireBridge.code model0 p H) (slice0 k)) U :=
    ByteTighten.oneCut dat (old.cuts k)
  have prior : ∀ i j, (mx0 (WireBridge.run model0 p H Y) (slice0 k)).cause i j → U.cause i j :=
    fun _ _ e => ⟨e.1,e.2.1,.inr (.inl e.2.2)⟩
  have enforced := ((Definite.together u fit h done fixed0 g ok).mp prior).1
  refine ⟨ok,fun _ _ _ => rfl,?_⟩
  apply (sparseIff u fit h done fixed0 g (WireBridge.projectAt ok)).mp
  exact ⟨enforced,fun i j step => mixedLocal u fit h done (H:=H) (Y:=Y) k i j step⟩

/-- One mixed competitor witnesses nonemptiness at every cut of the
    specified recording. Its full RF, data, and write order are fixed.
    This assertion does not require the cuts to be past-closed for the
    new cause relation. -/
theorem mixedWitness {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) :
    ∃ T : Execution (Carrier model0 p ⊕ Node) Nat,
      Consistent (WireBridge.code model0 p H) T ∧ T.readsFrom=((WireBridge.run model0 p H Y)).readsFrom ∧
      T.readValue=((WireBridge.run model0 p H Y)).readValue ∧ T.coherence=((WireBridge.run model0 p H Y)).coherence ∧
      (∀ a b, ((WireBridge.run model0 p H Y)).cause a b → T.cause a b) ∧
      ∀ k, let U := mx0 T (slice0 k)
           Consistent (mp0 (WireBridge.code model0 p H) (slice0 k)) U ∧ WireBridge.Observed v n k U ∧
             Neighbors u fit h done p H k (Fuse.dataPart U) := by
  exact ⟨(mixedExtension u fit h done p H Y),ByteTighten.consistent (mixedData u fit h done fixed0 g),rfl,rfl,rfl,
    fun _ _ edge => .inr (.inl edge),mixedWitnessAt u fit h done fixed0 g⟩

#assert_proof_axioms mixedLocal
#assert_proof_axioms mixedWitnessAt
#assert_proof_axioms mixedWitness
#print axioms mixedWitness
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
