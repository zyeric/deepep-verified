import NTReuseRing

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
open ByteTighten (compatible clipped)
set_option maxRecDepth 65536
set_option maxHeartbeats 200000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "z" => W2.Rise.model u fit h done
local notation "event0" => IngressLabel.event u fit h done
local notation "ch0" => channels u h done fit
local notation "E0" => Carrier z p ⊕ Pulse.Node
local notation "sl" => WireBridge.slice z p
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

/-- A late metadata take may be active in a completed cut, so skipping
    it at earlier cuts does not suffice for a single all-cuts witness. -/
theorem metadataNoAllNeighbors {H : Checks p → (z).source.g.E} {Y : Execution (Carrier z p) Nat}
    (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (k : Nat) (d c s : D) (r : Reader) (i j : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (need : ((Consumer.plan ch0 d).chan c).needed r s i b false)
    (older : i.val < j.val)
    (slot : ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j)
    (openCut : ¬ v.Finished k)
    (newLive : Live z p k (.inl (event0 d c s (.put j b)))) :
    ¬ ∃ Z : Execution E0 Nat,
      _root_.W2.Mask.Past Z (sl k) ∧
      Consistent (maskP (WireBridge.code z p H) (sl n)) (maskX Z (sl n)) ∧
      Neighbors u fit h done p H n (Fuse.dataPart (maskX Z (sl n))) := by
  rintro ⟨Z,past,valid,near⟩
  let a : Carrier z p := .inl (event0 d c s (.take r false i b))
  let w : Carrier z p := .inl (event0 d c s (.put j b))
  have hit := reuseLocal u fit h done (p:=p) (H:=H) d c s r false i j b need older slot
  have full := (g.full n).mpr (Nat.le_refl n)
  have both := ByteTighten.localAt.mpr ⟨full a,full w,hit⟩
  have dat := ByteTighten.masked (actual u fit h done fixed0 g) (g.actual.restriction n)
  have ok := WireBridge.projectAt valid
  have edge := ByteTighten.generate dat (R:=(Fuse.dataPart (maskX Z (sl n))).cause)
    (fun _ _ _ => ok.causeTrans) near.2 a w both
  exact metadataReuseBlocked u fit h done (p:=p) k d c s r i j b openCut newLive Z past edge.2.2

#assert_proof_axioms metadataNoAllNeighbors
#print axioms metadataNoAllNeighbors

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
