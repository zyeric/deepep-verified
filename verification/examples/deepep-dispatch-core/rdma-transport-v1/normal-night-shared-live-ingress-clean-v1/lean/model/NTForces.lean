import NTCut
import NTMetadata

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

/-- All compatible links suffice for the read-before-overwrite causal
    edge on each selected payload take, including every padding byte. -/
theorem payloadProtect {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (g : Join.Recorded md0 p H Y)
    {k : Nat} {U : Execution E0 Nat}
    (ok : Consistent (cutP (WireBridge.code md0 p H) (cal0 k)) U)
    (links : ByteTighten.Links (cutP (WireBridge.code md0 p H) (cal0 k)) q0 num0 cal0 U)
    (d c s : D) (r : Reader) (i j : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (need : ((Consumer.plan ch0 d).chan c).needed r s i b true) (older : i.val < j.val)
    (slot : ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j)
    (right : L0 k (.inl (ev0 d c s (.put j b)))) :
    U.cause (.inl (.inl (ev0 d c s (.take r true i b)))) (.inl (.inl (ev0 d c s (.put j b)))) := by
  have hit := reuseLocal u fit h done (p:=p) (H:=H) d c s r true i j b need older slot
  apply (ByteTighten.linksIff ok).mp links
  exact (ByteTighten.timeAtCut k).mpr ⟨right,
    ⟨hit.left,hit.right,congrArg Sum.inl hit.addr,hit.first,hit.last,hit.order⟩,
    payloadBeforePut u fit h done g d c s r i j b need older slot⟩

/-- Exact residual in terms of native operations. For payload takes
    there is no residual. For metadata the only remaining choices are
    later same-slot puts already live at an unfinished cut. -/
theorem byteAlternatives {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {k : Nat} {U : Execution E0 Nat}
    (ok : Consistent (cutP (WireBridge.code md0 p H) (cal0 k)) U)
    (links : ByteTighten.Links (cutP (WireBridge.code md0 p H) (cal0 k)) q0 num0 cal0 U)
    (d c s : D) (r : Reader) (data : Bool) (i : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access (.inl (.inl (ev0 d c s (.take r data i b)))) = .read) :
    let a : E0 := .inl (.inl (ev0 d c s (.take r data i b)))
    (U.readsFrom a=((WireBridge.run md0 p H Y)).readsFrom a ∧ U.readValue a=((WireBridge.run md0 p H Y)).readValue a) ∨
    (data=false ∧ ∃ j : ((Consumer.plan ch0 d).chan c).T s, i.val < j.val ∧ ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j ∧
        U.readsFrom a = .inl (.inl (ev0 d c s (.put j b))) ∧
        ∃ t, ¬v.Finished t ∧ L0 t (.inl (ev0 d c s (.put j b)))) := by
  intro a
  have qa : q0 a := IngressLabel.unexposed u fit h done d c s (.take r data i b)
  rcases cutAlternatives u fit h done fixed0 g ok links qa rd with same|early
  · exact .inl ⟨same,(ok.valueAgreement rd).trans ((congrArg ((WireBridge.code md0 p H)).writeValue same).trans
      ((canonicalExecution fixed0 g).full.valueAgreement (_root_.W2.Mask.rd.mp rd).2).symm)⟩
  have qw := ((mixedData u fit h done fixed0 g).closed _ _ early.2.1).mpr qa
  have na : num0 a=i.val+1 := (IngressLabel.takeLabel u fit h done d c s r data i b).2.1
  have lt : i.val + 1 < num0 (U.readsFrom a) := na ▸ early.2.2.1
  obtain ⟨j,older,slot,source⟩ := newerPut u fit h done (p:=p) (H:=H) d c s r data i b
    (U.readsFrom a) qw early.1 early.2.1 lt
  have e : ByteTighten.Early (WireBridge.code md0 p H) num0 cal0 a (.inl (.inl (ev0 d c s (.put j b)))) := source ▸ early
  have need := (IngressLabel.takeReads u fit h done d c s r data i b).mp (_root_.W2.Mask.rd.mp rd).2
  cases data with
  | true => exact False.elim (e.2.2.2.2 (payloadBeforePut u fit h done g d c s r i j b need older slot))
  | false =>
    exact .inr ⟨rfl,j,older,slot,source,(metadataEarly u fit h done (p:=p) (H:=H)
      d c s r i j b older slot).mp e⟩

/-- The exact choice set needs no control-value or residual-cause
    hypothesis for the native byte itself. Each option is realizable
    with all controls, old causes and the original Past slices. -/
theorem byteChoices {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {k : Nat} (d c s : D) (r : Reader) (data : Bool) (i : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx)
    (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access (.inl (.inl (ev0 d c s (.take r data i b)))) = .read)
    (w : E0) :
    let a : E0 := .inl (.inl (ev0 d c s (.take r data i b)))
    (∃ U, Consistent (cutP (WireBridge.code md0 p H) (cal0 k)) U ∧
      ByteTighten.Links (cutP (WireBridge.code md0 p H) (cal0 k)) q0 num0 cal0 U ∧ U.readsFrom a=w) ↔
      w=.inl (.inl (ev0 d c s (.put i b))) ∨
      (data=false ∧ ∃ j : ((Consumer.plan ch0 d).chan c).T s, i.val < j.val ∧ ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j ∧
        w = .inl (.inl (ev0 d c s (.put j b))) ∧
        ∃ t, ¬v.Finished t ∧ L0 t (.inl (ev0 d c s (.put j b)))) := by
  intro a
  have ref : ((WireBridge.run md0 p H Y)).readsFrom a = .inl (.inl (ev0 d c s (.put i b))) :=
    congrArg Sum.inl ((g.actual.physicalData (ev0 d c s (.take r data i b))).1.trans
      (congrArg Sum.inl (IngressLabel.takeLabel u fit h done d c s r data i b).2.2.2))
  constructor
  · rintro ⟨U,valid,links,rfl⟩
    exact (byteAlternatives u fit h done fixed0 g valid links d c s r data i b rd).imp_left
      (fun old => old.1.trans ref)
  intro choice
  have found : ∃ T, Windowed u fit h done p H T ∧ T.readsFrom a=w := by
    apply (windowIff u fit h done fixed0 g rd w).mpr
    rcases choice with old|⟨rfl,j,older,slot,rfl,live⟩
    · exact .inl (old.trans ref.symm)
    exact .inr ⟨IngressLabel.unexposed u fit h done d c s (.take r false i b),
      (metadataEarly u fit h done (p:=p) (H:=H) d c s r i j b older slot).mpr live⟩
  obtain ⟨T,win,rf⟩ := found
  exact ⟨_,win.1.cuts k,ByteTighten.linksAtCut win.1.links k,rf⟩

#assert_proof_axioms payloadProtect
#assert_proof_axioms byteAlternatives
#assert_proof_axioms byteChoices
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
