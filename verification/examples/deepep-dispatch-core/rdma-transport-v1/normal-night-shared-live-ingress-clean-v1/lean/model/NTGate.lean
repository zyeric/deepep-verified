import NTOnly
import NTIngressAccess
import NTReceipt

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

/- W2 release/acquire receipts for exactly the W3 calendar-compatible
    adjacent comparisons. No input projection may be swapped. -/

theorem receiptProjects {H : Checks p → (md0).source.g.E}
    {T : Execution E0 Nat} (win : Windowed u fit h done p H T) :
    ∃ V, Receipt.Series (Receipt.code (WireBridge.code md0 p H) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) V (Receipt.cut cal0 (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) ∧ Fuse.dataPart V = T :=
  (Receipt.series_iff _ _ _ _).mpr ⟨⟨win.1.ok,win.1.past,win.1.cuts⟩,win.1.links⟩

theorem guardedCut {H : Checks p → (md0).source.g.E}
    {k : Nat} {V : Execution (Receipt.Event (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) Nat}
    (ok : Consistent (cutP (Receipt.code (WireBridge.code md0 p H) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) ((Receipt.cut cal0 (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) k)) V)
    (observed : WireBridge.Observed v n k (Fuse.dataPart V))
    (enforced : Enforces u fit h done p H k (Fuse.dataPart (Fuse.dataPart V))) :
    AtWindow u fit h done p H k (Fuse.dataPart V) := by
  obtain ⟨valid,links⟩ := ByteTighten.receiptAt ok
  exact ⟨valid,links,observed,enforced⟩

theorem guardedOpen {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {k : Nat} (running : ¬v.Finished k) {V : Execution (Receipt.Event (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) Nat}
    (ok : Consistent (cutP (Receipt.code (WireBridge.code md0 p H) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) ((Receipt.cut cal0 (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) k)) V)
    (observed : WireBridge.Observed v n k (Fuse.dataPart V))
    (enforced : Enforces u fit h done p H k (Fuse.dataPart (Fuse.dataPart V))) :
    ∀ a, (cutP (WireBridge.code md0 p H) (cal0 k)).access a=.read →
      (Fuse.dataPart V).readsFrom a=((WireBridge.run md0 p H Y)).readsFrom a ∧ (Fuse.dataPart V).readValue a=((WireBridge.run md0 p H Y)).readValue a :=
  unfinishedReads u fit h done fixed0 g running (guardedCut u fit h done ok observed enforced)

theorem guardedSeries {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (T : Execution E0 Nat) :
    Windowed u fit h done p H T ↔
      ∃ V, Receipt.Series (Receipt.code (WireBridge.code md0 p H) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) V (Receipt.cut cal0 (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) ∧ Fuse.dataPart V=T ∧
      ∀ k, let U := Fuse.dataPart (cutY V ((Receipt.cut cal0 (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) k))
           WireBridge.Observed v n k U ∧ Enforces u fit h done p H k (Fuse.dataPart U) := by
  constructor
  · intro win
    obtain ⟨V,series,eq⟩ := receiptProjects u fit h done win
    refine ⟨V,series,eq,?_⟩
    subst T
    exact fun k => ⟨(win.2 k).1,(win.2 k).2.1⟩
  rintro ⟨V,series,rfl,tests⟩
  obtain ⟨projection,bound⟩ := Receipt.forget series
  exact (leanWindow u fit h done fixed0 g _).mpr
    ⟨projection.valid,bound,fun k => ⟨projection.past k,projection.cuts k,tests k⟩⟩

theorem guardedChoices {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {k : Nat} {a : E0} (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access a = .read) (w : E0) :
    (∃ V, Receipt.Series (Receipt.code (WireBridge.code md0 p H) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) V (Receipt.cut cal0 (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) ∧ (Fuse.dataPart V).readsFrom a=w ∧
      ∀ t, let U := Fuse.dataPart (cutY V ((Receipt.cut cal0 (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0)) t))
           WireBridge.Observed v n t U ∧ Enforces u fit h done p H t (Fuse.dataPart U)) ↔
    w=((WireBridge.run md0 p H Y)).readsFrom a ∨ (v.Finished k ∧ LateMask u fit h done p a w) := by
  rw [← concreteOptions u fit h done fixed0 g rd w]
  constructor
  · rintro ⟨V,series,rf,tests⟩
    exact ⟨_,(guardedSeries u fit h done fixed0 g _).mpr ⟨V,series,rfl,tests⟩,rf⟩
  rintro ⟨T,win,rf⟩
  obtain ⟨V,series,eq,tests⟩ := (guardedSeries u fit h done fixed0 g T).mp win
  subst T
  exact ⟨V,series,rf,tests⟩

#assert_proof_axioms receiptProjects
#assert_proof_axioms guardedCut
#assert_proof_axioms guardedOpen
#assert_proof_axioms guardedSeries
#assert_proof_axioms guardedChoices
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
