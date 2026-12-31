import EVFundedVersion
import EVSourceIsolation

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 380000

variable {B : Launch} {v : Pair.Trace B} {m k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v m) (done : v.Finished m)
local notation "model0" => W2.Rise.model u fit h done
local notation "cutY" => _root_.W2.Mask.execution
local notation "cutP" => _root_.W2.Mask.program

open EveningC (Read)

structure UnifiedCall (p : Posting v) (f : Checks p → (model0).source.g.E)
    (X : Execution (Carrier model0 p) Nat) : Prop where
  result : Resolved model0 p f X
  wire : CanonicalExecution model0 p f X
  agreement : Repayments model0 p f X
  exact : ∀ k a b, (cutY X (Live model0 p k)).cause a b ↔
    Chain (SourceNative.Within u fit h done p f X.readsFrom k) a b
  residual : ∀ Z, Consistent (WireBridge.base model0 p f) Z → Z.readsFrom = X.readsFrom →
    ∀ k, (∀ a b, (cutY X (Live model0 p k)).cause a b →
        (cutY Z (Live model0 p k)).cause a b) ↔
      ∀ i j, Live model0 p k (.inl j) →
        SourceNative.Need u fit h done p f X.readsFrom i j → Z.cause (.inl i) (.inl j)
  missing : let Z := SourceQueue.kept u fit h done p X
            SourceOrder.Eligible model0 p f X Z ∧
            (∀ i j, SourceNative.Queue u fit h done i j → Z.cause (.inl i) (.inl j)) ∧
            ∀ d, ∀ x : Visit v d m, SourceVisit.Actions model0 p f Z x ∧
              SourceVisit.Packet model0 p f Z x ∧ ¬ Join.Recorded model0 p f Z
  rows : ∀ d, ∀ x : Visit v d m, Inspected model0 p f X x ∧
    ∀ field k w a,
      let P := cutP (WireBridge.code model0 p f) (WireBridge.slice model0 p k)
      let Z := cutY (WireBridge.run model0 p f X) (WireBridge.slice model0 p k)
      let expected := m ≤ k ∧ w = emitter model0 p x field ∧ a = reconstruct model0 p X x field
      (Read P Z (.inl (.inl (DHost.sample ((model0).observers.host d) x.row field))) (.inl w) a ↔ expected) ∧
      (Read P Z (.inl (.inl (queueRead model0 x.row field))) (.inl w) a ↔ expected)
  keys : ∀ d r s t j, (Output.keys B d r)[j]? = some (s,t) ↔
    ∃ x : Visit v d m, x.row.r = r ∧ originKey x = (s,t) ∧ number x = j ∧
      Inspected model0 p f X x ∧
      (∀ y : Visit v d m, y.row.r = r → (originKey y = (s,t) ∨ number y = j) → y = x) ∧
      ∀ field, reconstruct model0 p X x field = outputWord u d r s t field

theorem linkCall
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Resolved model0 p H Y) : UnifiedCall u fit h done p H Y := by
  have fixed0 : OnGraph model0 := g.strength.fixed
  have r : Join.Recorded model0 p H Y := g.recorded
  have same := canonicalExecution (u := u) (fit := fit) (h := h) (done := done)
    (p := p) (J := H) (Z := Y) fixed0 r
  refine ⟨g,same,repayments (z := model0) g same,?_,?_,?_,?_,inspectEntry (z := model0) g⟩
  · exact SourceNative.exactAt u fit h done (p := p) (F0 := H) (X := Y) fixed0 r
  · intro Z ok rf
    exact SourceNative.allAt u fit h done (p := p) (F0 := H) (X := Y) (Z := Z) fixed0 r ok rf
  · have gap := SourceQueue.splitRails u fit h done (p := p) (F0 := H) (X := Y) fixed0 r
    exact ⟨gap.1,gap.2.2.1,gap.2.2.2.1⟩
  · intro d x
    exact ⟨inspect (z := model0) g x,wiredRead (z := model0) g same x⟩

theorem callOnly (strong : Strength model0) (p : Posting v) :
    ∃ H Y, UnifiedCall u fit h done p H Y ∧
      ∀ J Z, BasisGraph model0 p J Z → H = J ∧ Y = Z := by
  obtain ⟨f,X,one,only⟩ := allPostings strong p
  exact ⟨f,X,linkCall u fit h done one,only⟩

#assert_proof_axioms linkCall
#assert_proof_axioms callOnly
#print axioms callOnly
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
