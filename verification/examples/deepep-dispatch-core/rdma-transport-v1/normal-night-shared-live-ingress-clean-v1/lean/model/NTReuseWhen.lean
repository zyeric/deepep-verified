import NTReuseOrder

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

/-- For a proposed old-read/new-write pair, the actual calendar is the
    exact remaining test. The clipped comparison uses the original p/H/Y. -/
theorem scheduledReuseIff {H : Checks p → (z).source.g.E} {Y : Execution (Carrier z p) Nat}
    (d c s : D) (r : Reader) (data : Bool)
    (i j : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (need : ((Consumer.plan ch0 d).chan c).needed r s i b data)
    (older : i.val < j.val)
    (slot : ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j) :
    let a : Carrier z p := .inl (event0 d c s (.take r data i b))
    let w : Carrier z p := .inl (event0 d c s (.put j b))
    (ByteTighten.clipped (mixedExtension u fit h done p H Y) sl).cause (.inl a) (.inl w) ↔
      ∀ k, Live z p k w → Live z p k a := by
  intro a w
  have hit := reuseLocal u fit h done (p:=p) (H:=H) d c s r data i j b need older slot
  exact ⟨fun edge => edge.2,fun gate => ⟨.inl
    ⟨hit.left,hit.right,congrArg Sum.inl hit.addr,hit.first,hit.last,hit.order⟩,gate⟩⟩

/-- Every Past-preserving execution omits this particular edge at a cut
    where the later write has entered and the old metadata take has not. -/
theorem metadataReuseBlocked (k : Nat) (d c s : D) (r : Reader)
    (i j : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (openCut : ¬ v.Finished k)
    (newLive : Live z p k (.inl (event0 d c s (.put j b)))) :
    ∀ Z : Execution E0 Nat, _root_.W2.Mask.Past Z (sl k) →
      ¬ Z.cause (.inl (.inl (event0 d c s (.take r false i b))))
        (.inl (.inl (event0 d c s (.put j b)))) := by
  intro Z past edge
  exact openCut ((metadataLiveIff u fit h done p k d c s r i b).mp (past _ _ edge newLive))

#assert_proof_axioms scheduledReuseIff
#assert_proof_axioms metadataReuseBlocked

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
