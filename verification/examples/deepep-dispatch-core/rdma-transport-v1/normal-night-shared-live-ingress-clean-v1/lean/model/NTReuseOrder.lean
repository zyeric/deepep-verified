import EVByteScheduled
import EVByteMetadata
import EVIngressEpoch

/-! Compare read-before-reuse with the original ingress calendar. -/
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

/-- Original RF backs an active ingress take with its own put at the
    very same cut. This holds also when no incoming cause reaches the put. -/
theorem reusePutLive (k : Nat) (d c s : D) (r : Reader) (data : Bool)
    (i : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (need : ((Consumer.plan ch0 d).chan c).needed r s i b data)
    (live : Live z p k (.inl (event0 d c s (.take r data i b)))) :
    Live z p k (.inl (event0 d c s (.put i b))) := by
  obtain ⟨_,_,_,cuts,_,_,_⟩ := W2.Rise.usable u fit h done
  let x := event0 d c s (.take r data i b)
  change W2.Full.prefixAt z k (event0 d c s (.put i b))
  rw [← (IngressLabel.takeLabel u fit h done d c s r data i b).2.2.2]
  exact (_root_.W2.Mask.exactRestriction (z).source.g.ok).mp
    (cuts.family.check k) x live ((IngressLabel.takeReads u fit h done d c s r data i b).mpr need)

/-- Same ingress fiber, same slot and byte, increasing tickets. The
    marked read may be a metadata take or a selected payload take. -/
theorem reuseLocal {H : Checks p → (z).source.g.E}
    (d c s : D) (r : Reader) (data : Bool)
    (i j : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (need : ((Consumer.plan ch0 d).chan c).needed r s i b data)
    (older : i.val < j.val)
    (slot : ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j) :
    ByteTighten.Local (WireBridge.base z p H) (dormant u fit h done p)
      (serial u fit h done p)
      (.inl (event0 d c s (.take r data i b)))
      (.inl (event0 d c s (.put j b))) := by
  let x := event0 d c s (.take r data i b)
  let w := event0 d c s (.put j b)
  have rd : (z).source.g.p.access x = .read :=
    (IngressLabel.takeReads u fit h done d c s r data i b).mpr need
  have wr : (z).source.g.p.access w = .write :=
    (IngressLabel.putLabel u fit h done d c s j b).1
  have addr : (z).source.g.p.address w = (z).source.g.p.address x :=
    (IngressLabel.putTakeAlias u fit h done d c s j i b b r data).mpr ⟨slot.symm,rfl⟩
  refine ⟨IngressLabel.unexposed u fit h done d c s (.take r data i b),
    IngressLabel.unexposed u fit h done d c s (.put j b),
    addr.symm,?_,?_,.inl ?_⟩
  · change (z).source.g.p.access x ≠ .other
    simp [rd]
  · change (z).source.g.p.access w ≠ .other
    simp [wr]
  change ByteIndex.nativeNumber u fit h done x < ByteIndex.nativeNumber u fit h done w
  rw [(IngressLabel.takeLabel u fit h done d c s r data i b).2.1,
    (IngressLabel.putLabel u fit h done d c s j b).2.2.1]
  exact Nat.add_lt_add_right older 1

#assert_proof_axioms reusePutLive
#assert_proof_axioms reuseLocal

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
