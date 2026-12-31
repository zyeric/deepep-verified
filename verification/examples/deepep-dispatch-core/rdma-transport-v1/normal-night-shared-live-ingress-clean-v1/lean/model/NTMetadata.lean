import NTReusePast
import NTWire

/-! The metadata-plane clock is later than some revised landing writes. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
set_option maxRecDepth 65536
set_option maxHeartbeats 240000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "md0" => W2.Rise.model u fit h done
local notation "ch0" => channels u h done fit
local notation "ev0" => IngressLabel.event u fit h done
local notation "E0" => Carrier md0 p ⊕ Pulse.Node

local notation "cal0" => WireBridge.slice md0 p
local notation "num0" => mixedSerial u fit h done p

theorem metadataEarly {H : Checks p → (md0).source.g.E}
    (d c s : D) (r : Reader)
    (i j : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (older : i.val < j.val)
    (slot : ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j) :
    let a : E0 := .inl (.inl (ev0 d c s (.take r false i b)))
    let w : E0 := .inl (.inl (ev0 d c s (.put j b)))
    ByteTighten.Early (WireBridge.code md0 p H) num0 cal0 a w ↔
      ∃ k, ¬ v.Finished k ∧ Live md0 p k (.inl (ev0 d c s (.put j b))) := by
  intro a w
  constructor
  · intro early
    refine Classical.byContradiction ?_
    intro no
    apply early.2.2.2.2
    intro t visible
    exact (metadataLiveIff u fit h done p t d c s r i b).mpr (Classical.byContradiction
      (fun openCut => no ⟨t,openCut,visible⟩))
  rintro ⟨t,openCut,early⟩
  have addr := (IngressLabel.putTakeAlias u fit h done d c s j i b b r false).mpr ⟨slot.symm,rfl⟩
  have lo : num0 a = i.val + 1 := (IngressLabel.takeLabel u fit h done d c s r false i b).2.1
  have hi : num0 w = j.val + 1 := (IngressLabel.putLabel u fit h done d c s j b).2.2.1
  refine ⟨(IngressLabel.putLabel u fit h done d c s j b).1,congrArg Sum.inl addr,?_,?_,?_⟩
  · rw [lo,hi]
    exact Nat.add_lt_add_right older 1
  · intro k live
    have stop := (metadataLiveIff u fit h done p k d c s r i b).mp live
    obtain ⟨_,_,_,_,same,_,_⟩ := W2.Rise.usable u fit h done
    change W2.Full.prefixAt md0 k (ev0 d c s (.put j b))
    rw [same]
    exact .inl stop
  · exact fun back => openCut ((metadataLiveIff u fit h done p t d c s r i b).mp (back t early))

theorem metadataSwap {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (d c s : D) (r : Reader)
    (i j : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (need : ((Consumer.plan ch0 d).chan c).needed r s i b false)
    (older : i.val < j.val)
    (slot : ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j)
    (k : Nat) (openCut : ¬ v.Finished k)
    (newLive : Live md0 p k (.inl (ev0 d c s (.put j b)))) :
    let a : E0 := .inl (.inl (ev0 d c s (.take r false i b)))
    let w : E0 := .inl (.inl (ev0 d c s (.put j b)))
    ∃ T : Execution E0 Nat,
      Windowed u fit h done p H T ∧
      T.cause=(ByteTighten.clipped (mixedExtension u fit h done p H Y) cal0).cause ∧
      T.coherence=((WireBridge.run md0 p H Y)).coherence ∧ (∀ i j, ((WireBridge.run md0 p H Y)).cause i j → T.cause i j) ∧
      T.readsFrom a=w ∧ T.readValue a=((WireBridge.code md0 p H)).writeValue w ∧ T.readsFrom a≠((WireBridge.run md0 p H Y)).readsFrom a ∧
      ∀ i, i≠a → T.readsFrom i=((WireBridge.run md0 p H Y)).readsFrom i ∧ T.readValue i=((WireBridge.run md0 p H Y)).readValue i := by
  intro a w
  have rd : (_root_.W2.Mask.program (WireBridge.code md0 p H) (cal0 n)).access a = .read :=
    _root_.W2.Mask.rd.mpr ⟨(g.full n).mpr (Nat.le_refl n) (.inl (ev0 d c s (.take r false i b))),
      (IngressLabel.takeReads u fit h done d c s r false i b).mpr need⟩
  exact windowInstall u fit h done fixed0 g rd
    (IngressLabel.unexposed u fit h done d c s (.take r false i b))
    ((metadataEarly u fit h done (p:=p) (H:=H) d c s r i j b older slot).mpr ⟨k,openCut,newLive⟩)

#assert_proof_axioms metadataEarly
#assert_proof_axioms metadataSwap
#print axioms metadataSwap
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
