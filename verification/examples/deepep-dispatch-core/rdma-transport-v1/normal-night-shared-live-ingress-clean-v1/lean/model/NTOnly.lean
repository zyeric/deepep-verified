import NTForces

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

def LateMask (q : Posting v) (a w : Carrier md0 q ⊕ Pulse.Node) : Prop :=
  ∃ d c s, ∃ r : Reader, ∃ i j : ((Consumer.plan ch0 d).chan c).T s, ∃ b : ByteIx,
    a = .inl (.inl (ev0 d c s (.take r false i b))) ∧
    w = .inl (.inl (ev0 d c s (.put j b))) ∧
    1536 ≤ b.val ∧ b.val < 1544 ∧ i.val < j.val ∧
    ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j ∧
    ∃ t, ¬v.Finished t ∧ Live md0 q t (.inl (ev0 d c s (.put j b)))

theorem onlyLateMask {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {k : Nat} {U : Execution E0 Nat} (atK : AtWindow u fit h done p H k U)
    {a : E0} (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access a = .read) :
    (U.readsFrom a=((WireBridge.run md0 p H Y)).readsFrom a ∧ U.readValue a=((WireBridge.run md0 p H Y)).readValue a) ∨
      (v.Finished k ∧ LateMask u fit h done p a (U.readsFrom a)) := by
  obtain ⟨ok,links,obs,enf⟩ := atK
  by_cases named : Named u fit h done p a
  · have src : U.readsFrom a=((WireBridge.run md0 p H Y)).readsFrom a :=
      Definite.namedRead u fit h done fixed0 g ok enf obs a rd named
    exact .inl ⟨src,(ok.valueAgreement rd).trans ((congrArg ((WireBridge.code md0 p H)).writeValue src).trans
      ((canonicalExecution fixed0 g).full.valueAgreement (_root_.W2.Mask.rd.mp rd).2).symm)⟩
  obtain ⟨d,c,s,m,rfl⟩ := quietSite u fit h done (p:=p) a named
  have native : (md0).source.g.p.access (ev0 d c s m) = .read := (_root_.W2.Mask.rd.mp rd).2
  cases m with
  | old addr =>
    have bad := (IngressLabel.kind u fit h done d c s (.old addr)).symm.trans native
    cases bad
  | put i b =>
    have bad := (IngressLabel.putLabel u fit h done d c s i b).1.symm.trans native
    cases bad
  | take r data i b =>
    rcases byteAlternatives u fit h done fixed0 g ok links d c s r data i b rd
      with same|⟨rfl,j,older,slot,eq,open0⟩
    · exact .inl same
    obtain ⟨stop,lo,hi⟩ := (IngressAccess.nativeMeta u fit h done (p:=p) (H:=H) k d c s r i b).mp rd
    exact .inr ⟨stop,d,c,s,r,i,j,b,rfl,eq,lo,hi,older,slot,open0⟩

/-- No assumption that the compared cut belongs to a global execution.
    The original calendar still comes from the specified completed model. -/
theorem unfinishedReads {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {k : Nat} (running : ¬ v.Finished k) {U : Execution E0 Nat}
    (atK : AtWindow u fit h done p H k U) (a : E0)
    (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access a = .read) :
    U.readsFrom a=((WireBridge.run md0 p H Y)).readsFrom a ∧ U.readValue a=((WireBridge.run md0 p H Y)).readValue a :=
  (onlyLateMask u fit h done fixed0 g atK rd).resolve_right (fun bad => running bad.1)

theorem concreteOptions {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {k : Nat} {a : E0} (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access a = .read) (w : E0) :
    (∃ T, Windowed u fit h done p H T ∧ T.readsFrom a=w) ↔
      w=((WireBridge.run md0 p H Y)).readsFrom a ∨ (v.Finished k ∧ LateMask u fit h done p a w) := by
  constructor
  · rintro ⟨T,win,rfl⟩
    exact (onlyLateMask u fit h done fixed0 g (restrictWindow u fit h done win k) rd).imp_left And.left
  intro options
  apply (windowIff u fit h done fixed0 g rd w).mpr
  rcases options with same|⟨_,d,c,s,r,i,j,b,rfl,rfl,_,_,older,slot,live⟩
  · exact .inl same
  exact .inr ⟨IngressLabel.unexposed u fit h done d c s (.take r false i b),
    (metadataEarly u fit h done (p:=p) (H:=H) d c s r i j b older slot).mpr live⟩

#assert_proof_axioms onlyLateMask
#assert_proof_axioms unfinishedReads
#assert_proof_axioms concreteOptions
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
