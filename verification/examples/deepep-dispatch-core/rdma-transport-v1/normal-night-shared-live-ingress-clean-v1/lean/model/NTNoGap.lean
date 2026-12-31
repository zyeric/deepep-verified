import NTSites
import NTCopy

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

/-- The abstract gap test is vacuous on this mixed program. Put/put
    is compatible by the real visits. The zero-th writer initializes. -/
theorem writeCalendar {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (a w : E0) (pair : ByteTighten.WritePair (WireBridge.code md0 p H) q0 num0 a w) :
    ByteTighten.compatible cal0 a w ∨ (((WireBridge.code md0 p H)).initializes a ∧ ¬ ((WireBridge.code md0 p H)).initializes w) := by
  obtain ⟨qw,wa,ww,addr,lt⟩ := pair
  have qa := ((mixedData u fit h done fixed0 g).closed a w addr).mpr qw
  have noInit : ¬ ((WireBridge.code md0 p H)).initializes w := fun init =>
    Nat.not_lt_zero _ ((quietInit u fit h done (p:=p) (H:=H) w qw init) ▸ lt)
  obtain ⟨d,c,s,m,rfl⟩ := quietSite u fit h done (p:=p) a qa
  change (md0).source.g.p.access (ev0 d c s m) = .write at wa
  cases m with
  | old offset =>
    exact .inr ⟨(IngressLabel.initializes u fit h done d c s (.old offset)).mpr True.intro,noInit⟩
  | take r data i b =>
    exact False.elim (CommVerify.DeepEP.Normal.Chain.Channel.Mem.nw r data i b
      ((IngressLabel.kind u fit h done d c s (.take r data i b)).symm.trans wa))
  | put i b =>
    have key := (IngressLabel.putTakeAlias u fit h done d c s i i b b 0 true).mpr ⟨rfl,rfl⟩
    have ni : num0 (.inl (.inl (ev0 d c s (.put i b)))) = i.val + 1 :=
      (IngressLabel.putLabel u fit h done d c s i b).2.2.1
    rw [ni] at lt
    obtain ⟨j,older,slot,rfl⟩ := newerPut u fit h done (p:=p) (H:=H) d c s 0 true i b w qw ww
      (addr.symm.trans (congrArg Sum.inl key)) lt
    exact .inl (writeBeforeWrite u fit h done g d c s i j b older slot)

theorem automaticGaps {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (T : Execution E0 Nat) : ByteTighten.Gaps (WireBridge.code md0 p H) q0 num0 cal0 T := by
  intro a w adjacent out halt
  exact False.elim (halt ((writeCalendar u fit h done fixed0 g a w adjacent.1).resolve_left out))

/-- The actual program needs no externally supplied write orientation
    or control-signal assumption in addition to the visible controls.
    The residual enforcement is still required. -/
theorem leanWindow {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (T : Execution E0 Nat) :
    Windowed u fit h done p H T ↔
      Consistent (WireBridge.code md0 p H) T ∧ ByteTighten.Links (WireBridge.code md0 p H) q0 num0 cal0 T ∧
      ∀ k, let U := cutY T (cal0 k)
           _root_.W2.Mask.Past T (cal0 k) ∧ Consistent (cutP (WireBridge.code md0 p H) (cal0 k)) U ∧
           WireBridge.Observed v n k U ∧ Enforces u fit h done p H k (Fuse.dataPart U) := by
  refine ⟨fun w => ⟨w.1.ok,w.1.links,fun k =>
    ⟨w.1.past k,w.1.cuts k,(w.2 k).1,(w.2 k).2.1⟩⟩,?_⟩
  rintro ⟨ok,links,cuts⟩
  refine ⟨⟨ok,fun k => (cuts k).2.1,fun k => (cuts k).1,links,
    automaticGaps u fit h done fixed0 g T⟩,?_⟩
  intro k U
  obtain ⟨_,valid,obs,enf⟩ := cuts k
  exact ⟨obs,enf,Definite.seenSignals valid obs⟩

/-- Once compatible links are enforced, *all* native write pairs
    recover their exact coherence relation, including initializers. -/
theorem writeRecovery {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {T : Execution E0 Nat} (ok : Consistent (WireBridge.code md0 p H) T) (links : ByteTighten.Links (WireBridge.code md0 p H) q0 num0 cal0 T)
    (a w : E0) (q : q0 w) :
    T.coherence a w ↔ ((WireBridge.run md0 p H Y)).coherence a w :=
  (ByteTighten.gapsIff (mixedData u fit h done fixed0 g) ok links).mp
    (automaticGaps u fit h done fixed0 g T) a w q

#assert_proof_axioms writeCalendar
#assert_proof_axioms automaticGaps
#assert_proof_axioms leanWindow
#assert_proof_axioms writeRecovery
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
