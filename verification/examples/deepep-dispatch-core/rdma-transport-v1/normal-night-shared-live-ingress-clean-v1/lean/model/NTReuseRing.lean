import NTReuseNext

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

/-- A full-ring step of four tickets gives an adjacent byte reuse when
    both endpoints are active in the same cut. -/
theorem fourTicketAdjacent {H : Checks p → (z).source.g.E} {Y : Execution (Carrier z p) Nat}
    (g : Join.Recorded z p H Y)
    (t : Nat) (d c s : D) (r : Reader) (data : Bool)
    (i j : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (need : ((Consumer.plan ch0 d).chan c).needed r s i b data)
    (step : j.val = i.val + 4)
    (oldLive : Live z p t (.inl (event0 d c s (.take r data i b))))
    (newLive : Live z p t (.inl (event0 d c s (.put j b)))) :
    ByteTighten.Adjacent (maskP (WireBridge.base z p H) (Live z p t))
      (dormant u fit h done p) (serial u fit h done p)
      (.inl (event0 d c s (.take r data i b))) (.inl (event0 d c s (.put j b))) := by
  let a : Carrier z p := .inl (event0 d c s (.take r data i b))
  let w : Carrier z p := .inl (event0 d c s (.put j b))
  let P := WireBridge.base z p H
  let Q := maskP P (Live z p t)
  have cap : ((Consumer.plan ch0 d).chan c).capacity = 4 := (rings u h done fit d c).1
  have slot : ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j := by
    change i.val % ((Consumer.plan ch0 d).chan c).capacity =
      j.val % ((Consumer.plan ch0 d).chan c).capacity
    rw [cap,step] <;> omega
  have hit := reuseLocal u fit h done (p:=p) (H:=H) d c s r data i j b need (by omega) slot
  have na : serial u fit h done p a = i.val + 1 :=
    (IngressLabel.takeLabel u fit h done d c s r data i b).2.1
  have nw : serial u fit h done p w = j.val + 1 :=
    (IngressLabel.putLabel u fit h done d c s j b).2.2.1
  have da : Q.access a = .read := _root_.W2.Mask.rd.mpr
    ⟨oldLive,(IngressLabel.takeReads u fit h done d c s r data i b).mpr need⟩
  have dw : Q.access w = .write := _root_.W2.Mask.wr.mpr
    ⟨newLive,(IngressLabel.putLabel u fit h done d c s j b).1⟩
  change ByteTighten.Adjacent Q (dormant u fit h done p) (serial u fit h done p) a w
  have lt : serial u fit h done p a < serial u fit h done p w := by
    rw [na,nw] <;> omega
  refine ⟨hit.right,hit.addr,by simp [da],.inr ⟨dw,lt,?_,fun bad => ?_⟩⟩
  · rintro ⟨m,addr,wr,lo,hi⟩
    have quiet : dormant u fit h done p m := (linked u fit h done g a m addr).mp hit.left
    cases m with
    | inr e => exact quiet True.intro
    | inl e =>
      obtain ⟨d',c',s',x,rfl⟩ := (IngressLabel.unexposedIff u fit h done e).mp quiet
      have store := (_root_.W2.Mask.wr.mp wr).2
      cases x with
      | old offset =>
        have n0 : serial u fit h done p (.inl (event0 d' c' s' (.old offset))) = 0 :=
          IngressLabel.number u fit h done d' c' s' (.old offset)
        change serial u fit h done p a <
          serial u fit h done p (.inl (event0 d' c' s' (.old offset))) at lo
        rw [na,n0] at lo
        omega
      | take reader select k byte =>
        exact CommVerify.DeepEP.Normal.Chain.Channel.Mem.nw reader select k byte
          ((IngressLabel.kind u fit h done d' c' s' (.take reader select k byte)).symm.trans store)
      | put k byte =>
        obtain ⟨dd,cc,ss,same,_⟩ := (IngressEpoch.putTakeAddressIff u fit h done
          d' c' s' d c s k i byte b r data).mp addr.symm
        subst d'
        subst c'
        subst s'
        change k.val % ((Consumer.plan ch0 d).chan c).capacity =
          i.val % ((Consumer.plan ch0 d).chan c).capacity at same
        rw [cap] at same
        have nk : serial u fit h done p (.inl (event0 d c s (.put k byte))) = k.val + 1 :=
          (IngressLabel.putLabel u fit h done d c s k byte).2.2.1
        change serial u fit h done p a < serial u fit h done p (.inl (event0 d c s (.put k byte))) at lo
        change serial u fit h done p (.inl (event0 d c s (.put k byte))) < serial u fit h done p w at hi
        rw [na,nk] at lo
        rw [nk,nw] at hi
        omega
  · cases da.symm.trans bad

#assert_proof_axioms fourTicketAdjacent

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
