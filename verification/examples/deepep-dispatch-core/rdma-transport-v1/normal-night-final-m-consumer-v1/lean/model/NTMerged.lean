import NTJoint
import NTChain
import NTOnly

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader get)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
set_option maxRecDepth 65536
set_option maxHeartbeats 300000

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

variable {log0 : Execution Pulse.Node Nat}

def Paired (q : Posting v) (J : Checks q → (md0).source.g.E) (L : Execution Pulse.Node Nat)
    (Z : Execution (Carrier md0 q ⊕ Pulse.Node) Nat) :=
  let s := WireBridge.slice md0 q
  let P := WireBridge.code md0 q J
  let R := ByteTighten.requests P (mixedQuiet u fit h done q) (mixedSerial u fit h done q) s
  let both := Receipt.union (Definite.allRequests u fit h done q J L) R
  Receipt.Fits P s both Z ∧ WireBridge.Window v n L Z

/-- A single log and a single projection of the combined receipt
    program. The upper window is not a sample-value equality. -/
theorem mergedReads {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (log : Poll.Tape v n log0) {T : Execution E0 Nat}
    (both : Paired u fit h done p H log0 T) :
    Windowed u fit h done p H T ∧ ∀ k, WireBridge.Stable v n k (cutY T (cal0 k)) := by
  obtain ⟨⟨V,series,rfl⟩,win⟩ := both
  obtain ⟨old,links,cuts⟩ := Definite.pairedCuts u fit h done log series win
  refine ⟨(leanWindow u fit h done fixed0 g _).mpr ⟨old.valid,links,?_⟩,
    fun k => (cuts k).2.2.2.1⟩
  exact fun k => ⟨old.past k,(cuts k).1,(cuts k).2.1,(cuts k).2.2.1⟩

theorem mergedExists {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (log : Poll.Tape v n log0) :
    ∃ T, Paired u fit h done p H log0 T ∧ T.readsFrom=((WireBridge.run md0 p H Y)).readsFrom ∧
      T.readValue=((WireBridge.run md0 p H Y)).readValue ∧ T.coherence=((WireBridge.run md0 p H Y)).coherence ∧
      (∀ i j, ((WireBridge.run md0 p H Y)).cause i j → T.cause i j) ∧ T.cause=((ByteTighten.clipped (ByteTighten.extend (WireBridge.code md0 p H) (Definite.issuedRun u fit h done p H Y) q0 num0) cal0)).cause := by
  obtain ⟨V,series,win,rest⟩ := jointReference u fit h done fixed0 g log
  exact ⟨_,⟨⟨V,series,rfl⟩,win⟩,rest⟩

theorem mergedIff {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (log : Poll.Tape v n log0) {k : Nat} {r : E0}
    (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access r=.read) (w : E0) :
    (∃ T, Paired u fit h done p H log0 T ∧ T.readsFrom r=w) ↔
      w=((WireBridge.run md0 p H Y)).readsFrom r ∨ (v.Finished k ∧ LateMask u fit h done p r w) := by
  rw [← concreteOptions u fit h done fixed0 g rd w]
  constructor
  · rintro ⟨T,both,rf⟩
    exact ⟨T,(mergedReads u fit h done fixed0 g log both).1,rf⟩
  intro one
  rcases (windowIff u fit h done fixed0 g rd w).mp one with rfl|⟨quiet,early⟩
  · obtain ⟨T,both,eq,_⟩ := mergedExists u fit h done fixed0 g log
    exact ⟨T,both,congrFun eq r⟩
  obtain ⟨V,series,cap,_,_,_,rf,_⟩ := jointReads u fit h done fixed0 g log rd w quiet early
  exact ⟨_,⟨⟨V,series,rfl⟩,cap⟩,rf⟩

/-- Any admitted comparison keeps the original report identities and
    all per-field reads in the same cuts as the byte observations. -/
theorem mergedAt {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (whole : Definite.Observations u fit h done p H Y)
    (log : Poll.Tape v n log0) {T : Execution E0 Nat}
    (both : Paired u fit h done p H log0 T) (k : Nat) :
    let U := cutY T (cal0 k)
    AtWindow u fit h done p H k U ∧ WireBridge.Stable v n k U ∧
      (∀ d, ∀ x : Visit v d n, Journey u fit h done p H k U x) ∧
      (∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
        Definite.HostRows u fit h done p H Y k U d r s t j) ∧
      (∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
        Definite.Reports u fit h done p H Y k U d r s t j) ∧
      (∀ a, (cutP (WireBridge.code md0 p H) (cal0 k)).access a = .read →
        (U.readsFrom a=((WireBridge.run md0 p H Y)).readsFrom a ∧ U.readValue a=((WireBridge.run md0 p H Y)).readValue a) ∨
        (v.Finished k ∧ LateMask u fit h done p a (U.readsFrom a))) := by
  intro U
  have res := whole.call.result
  obtain ⟨win,stable⟩ := mergedReads u fit h done res.strength.fixed res.recorded log both
  have part := restrictWindow u fit h done win k
  have ok := win.1.cuts k
  have queue := Definite.queueOfEdges u fit h done res ok (win.2 k).2.1
  exact ⟨part,stable k,fun _ x => journey u fit h done whole ok x,whole.hosts k U ok,
    (whole.tables k U ok).mpr queue,fun _ rd => onlyLateMask u fit h done res.strength.fixed res.recorded part rd⟩

#assert_proof_axioms mergedReads
#assert_proof_axioms mergedExists
#assert_proof_axioms mergedIff
#assert_proof_axioms mergedAt
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
