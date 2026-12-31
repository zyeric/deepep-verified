import NTMerged
import NWPairAt
import NTInlet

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

/-- For a lone slice of the joint program the release/acquire effects
    suffice for enforcement, stability and byte links. The ceiling on
    control versions is used precisely for observed control values. -/
theorem combinedSlice {H : Checks p → (md0).source.g.E}
    (log : Poll.Tape v n log0) {k : Nat}
    {V : Execution (Receipt.Event (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) Nat}
    (valid : Consistent (cutP (Receipt.code (WireBridge.code md0 p H) (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) ((Receipt.cut cal0 (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) k)) V) :
    let T := Fuse.dataPart V
    Consistent (cutP (WireBridge.code md0 p H) (cal0 k)) T ∧
    ByteTighten.Links (cutP (WireBridge.code md0 p H) (cal0 k)) q0 num0 cal0 T ∧
    Enforces u fit h done p H k (Fuse.dataPart T) ∧ WireBridge.Stable v n k T ∧
    (WireBridge.Observed v n k T ↔ WireBridge.LocalCap v n k log0 T) := by
  intro T
  obtain ⟨ok,enf,sig,stable⟩ := Definite.armedCut u fit h done log (Receipt.leftAt valid)
  refine ⟨ok,?_,enf,stable,?_⟩
  · intro a b next
    obtain ⟨live,required⟩ := (ByteTighten.nextAtCut k).mp next
    exact (Receipt.visiblePair valid (required.1.2 k live) live).2 required
  exact (WireBridge.cap_iff log ok stable).trans
    ⟨And.right,fun cap => ⟨sig,cap⟩⟩

/-- Data reads do not need the separate assumption on control values.
    The implication is pointwise and includes the explicit late mask
    exception, rather than a promise to extend an arbitrary whole cut. -/
theorem combinedData {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (log : Poll.Tape v n log0) {k : Nat} {V : Execution (Receipt.Event (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) Nat}
    (valid : Consistent (cutP (Receipt.code (WireBridge.code md0 p H) (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) ((Receipt.cut cal0 (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) k)) V)
    (a : Carrier md0 p) (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access (.inl a)=.read) :
    let T := Fuse.dataPart V
    (T.readsFrom (.inl a)=.inl (Y.readsFrom a) ∧ T.readValue (.inl a)=Y.readValue a) ∨
      (v.Finished k ∧ LateMask u fit h done p (.inl a) (T.readsFrom (.inl a))) := by
  intro T
  obtain ⟨ok,links,enf,_⟩ := combinedSlice u fit h done log valid
  by_cases seen : Named u fit h done p (.inl a)
  · exact .inl (Definite.mixedRead u fit h done fixed0 g ok enf a seen rd)
  have choice : ∃ Z, Windowed u fit h done p H Z ∧ Z.readsFrom (.inl a)=T.readsFrom (.inl a) := by
    apply (windowIff u fit h done fixed0 g rd _).mpr
    exact (cutAlternatives u fit h done fixed0 g ok links seen rd).imp_right (fun hit => ⟨seen,hit⟩)
  rcases (concreteOptions u fit h done fixed0 g rd _).mp choice with same|late
  · exact .inl ⟨same,(ok.valueAgreement rd).trans ((congrArg ((WireBridge.code md0 p H)).writeValue same).trans
      ((canonicalExecution fixed0 g).full.valueAgreement (_root_.W2.Mask.rd.mp rd).2).symm)⟩
  exact .inr late

theorem oneDataSource {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (log : Poll.Tape v n log0) {k : Nat}
    (a : Carrier md0 p) (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access (.inl a)=.read) (w : E0) :
    (∃ V, Consistent (cutP (Receipt.code (WireBridge.code md0 p H) (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) ((Receipt.cut cal0 (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) k)) V ∧ (Fuse.dataPart V).readsFrom (.inl a)=w) ↔
      (∃ T, Paired u fit h done p H log0 T ∧ T.readsFrom (.inl a)=w) := by
  constructor
  · rintro ⟨V,valid,rfl⟩
    apply (mergedIff u fit h done fixed0 g log rd _).mpr
    exact (combinedData u fit h done fixed0 g log valid a rd).imp_left And.left
  rintro ⟨T,⟨⟨V,series,rfl⟩,_⟩,rf⟩
  exact ⟨_,series.cuts k,rf⟩

/-- This also constrains an arbitrary *one-cut* candidate, including
    its host, queue and all copied fields. No Known/Observed input. -/
theorem oneCutConsumers {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (whole : Definite.Observations u fit h done p H Y)
    (log : Poll.Tape v n log0) {k : Nat} {V : Execution (Receipt.Event (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) Nat}
    (valid : Consistent (cutP (Receipt.code (WireBridge.code md0 p H) (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) ((Receipt.cut cal0 (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) k)) V) :
    let T := Fuse.dataPart V
    (¬ v.Finished k → ∀ a, (cutP (WireBridge.code md0 p H) (cal0 k)).access (.inl a)=.read →
      T.readsFrom (.inl a)=.inl (Y.readsFrom a) ∧ T.readValue (.inl a)=Y.readValue a) ∧
    (∀ d, ∀ x : Visit v d n, Journey u fit h done p H k T x) ∧
    (∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
      Definite.HostRows u fit h done p H Y k T d r s t j) ∧
    (∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
      Definite.Reports u fit h done p H Y k T d r s t j) := by
  intro T
  obtain ⟨ok,_,enf,_⟩ := combinedSlice u fit h done log valid
  have res := whole.call.result
  have queue := Definite.queueOfEdges u fit h done res ok enf
  refine ⟨?_,fun _ x => journey u fit h done whole ok x,whole.hosts k T ok,
    (whole.tables k T ok).mpr queue⟩
  intro before a rd
  exact (combinedData u fit h done res.strength.fixed res.recorded log valid a rd).resolve_right
    (fun late => before late.1)

/-- For an unfinished cut the first-missing-version condition is
    necessary and sufficient for the entire mixed active read table.
    No whole-run extension of this candidate is required. -/
theorem openTableIff {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (whole : Definite.Observations u fit h done p H Y)
    (log : Poll.Tape v n log0) {k : Nat} (unfinished : ¬ v.Finished k) {V : Execution (Receipt.Event (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) Nat}
    (valid : Consistent (cutP (Receipt.code (WireBridge.code md0 p H) (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) ((Receipt.cut cal0 (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) k)) V) :
    let T := Fuse.dataPart V
    Definite.StopsAt v n k log0 T ↔
      ∀ a, (cutP (WireBridge.code md0 p H) (cal0 k)).access a=.read →
        T.readsFrom a=(WireBridge.run md0 p H Y).readsFrom a ∧
        T.readValue a=(WireBridge.run md0 p H Y).readValue a := by
  intro T
  have res := whole.call.result
  obtain ⟨ok,links,enf,_⟩ := combinedSlice u fit h done log valid
  have tests : Definite.StopsAt v n k log0 T ↔ WireBridge.Observed v n k T :=
    Definite.arrivedAt u fit h done log (Receipt.leftAt valid)
  refine tests.trans ⟨fun obs => unfinishedReads u fit h done res.strength.fixed res.recorded
    unfinished ⟨ok,links,obs,enf⟩,?_⟩
  intro same a got now
  have rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access (.inr a)=.read :=
    _root_.W2.Mask.rd.mpr ⟨⟨now,.inr got⟩,Pulse.rd.mpr got⟩
  exact (same _ rd).2

theorem oneCutSpans {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (whole : Definite.Observations u fit h done p H Y)
    (log : Poll.Tape v n log0) {k : Nat} {V : Execution (Receipt.Event (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) Nat}
    (valid : Consistent (cutP (Receipt.code (WireBridge.code md0 p H) (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) ((Receipt.cut cal0 (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) k)) V) :
    ∀ d, ∀ x : Visit v d n, ∀ j : (Consumer.plan ch0 d).Event x.row.r,
      DLayout.RowLink v n d x.row.r (Consumer.plan ch0 d) x.row.item j →
      ∀ b : ByteIx, ∀ f t : CommVerify.DeepEP.Normal.F,
        Spans u fit h done p H Y k (Fuse.dataPart V) x j b f t := by
  obtain ⟨ok,links,enf,_⟩ := combinedSlice u fit h done log valid
  exact fun _ x j link => spans u fit h done whole ⟨ok,links,enf⟩ x j link

#assert_proof_axioms openTableIff
#assert_proof_axioms oneCutSpans
#assert_proof_axioms combinedSlice
#assert_proof_axioms combinedData
#assert_proof_axioms oneDataSource
#assert_proof_axioms oneCutConsumers
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
