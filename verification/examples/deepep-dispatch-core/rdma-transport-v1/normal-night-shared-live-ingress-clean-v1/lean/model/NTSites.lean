import NTWire
import EVIngressEpoch

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader get)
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
local notation "q0" => mixedQuiet u fit h done p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "L0" => Live md0 p

theorem quietSite (a : E0) (q : q0 a) :
    ∃ d c s, ∃ x : ((Consumer.plan ch0 d).chan c).Mem s, a = .inl (.inl (ev0 d c s x)) := by
  rcases a with (a|l)
  · rcases a with (a|l)
    · obtain ⟨d,c,s,m,rfl⟩ := (IngressLabel.unexposedIff u fit h done a).mp q
      exact ⟨d,c,s,m,rfl⟩
    · exact False.elim (q True.intro)
  exact False.elim (q True.intro)

theorem quietInit {H : Checks p → (md0).source.g.E}
    (a : E0) (q : q0 a) (init : ((WireBridge.code md0 p H)).initializes a) :
    num0 a = 0 := by
  obtain ⟨d,c,s,m,rfl⟩ := quietSite u fit h done (p:=p) a q
  obtain ⟨offset,rfl⟩ := (IngressLabel.initializesIffOld u fit h done d c s m).mp init
  exact IngressLabel.number u fit h done d c s (.old offset)

/-- A strictly later writer at an ingress read is an actual put in
    exactly this domain, channel, source, ring slot and byte. -/
theorem newerPut {H : Checks p → (md0).source.g.E}
    (d c s : D) (r : Reader) (data : Bool) (i : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (w : E0) (q : q0 w) (wr : ((WireBridge.code md0 p H)).access w = .write)
    (addr : ((WireBridge.code md0 p H)).address w = ((WireBridge.code md0 p H)).address (.inl (.inl (ev0 d c s (.take r data i b)))))
    (later : i.val + 1 < num0 w) :
    ∃ j : ((Consumer.plan ch0 d).chan c).T s, i.val < j.val ∧ ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j ∧
      w = .inl (.inl (ev0 d c s (.put j b))) := by
  obtain ⟨d',c',s',m,rfl⟩ := quietSite u fit h done (p:=p) w q
  change (md0).source.g.p.access (ev0 d' c' s' m) = .write at wr
  change i.val + 1 < ByteIndex.nativeNumber u fit h done (ev0 d' c' s' m) at later
  cases m with
  | old offset =>
    rw [IngressLabel.number u fit h done d' c' s' (.old offset)] at later
    exact False.elim (Nat.not_lt_zero _ later)
  | take rr mode t k =>
    exact False.elim (CommVerify.DeepEP.Normal.Chain.Channel.Mem.nw rr mode t k
      ((IngressLabel.kind u fit h done d' c' s' (.take rr mode t k)).symm.trans wr))
  | put j a =>
    have same := (IngressEpoch.putTakeAddressIff u fit h done
      d' c' s' d c s j i a b r data).mp (Sum.inl.inj addr)
    obtain ⟨dd,cc,ss,slot,bytes⟩ := same
    subst d'
    subst c'
    subst s'
    subst a
    rw [(IngressLabel.putLabel u fit h done d c s j b).2.2.1] at later
    exact ⟨j,Nat.lt_of_succ_lt_succ later,slot.symm,rfl⟩

#assert_proof_axioms quietSite
#assert_proof_axioms quietInit
#assert_proof_axioms newerPut
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
