import EVUnread
import EVQueryAt

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 690000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
open Pulse (Node)
open WireBridge (Observed slice)
open EveningC (Read)
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution
local notation "msk" => Live model0 p
local notation "joinedP" f:arg l:arg => _root_.W2.Mask.program (WireBridge.code model0 p f)
    (WireBridge.slice model0 p l)
local notation "joinedY" f:arg x:arg l:arg => _root_.W2.Mask.execution (WireBridge.run model0 p f x)
    (WireBridge.slice model0 p l)

local notation "dataP" f:arg l:arg => cutP (WireBridge.base model0 p f) (Live model0 p l)
local notation "visible0" => Joined model0 p (Exposed u fit h done)

theorem mixedSpectrum {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (k : Nat) (rf : Carrier model0 p ⊕ Node → Carrier model0 p ⊕ Node)
    (val : Carrier model0 p ⊕ Node → Nat) :
    let P := joinedP H k
    let X := joinedY H Y k
    (∃ T, Consistent P T ∧ Observed v n k T ∧
      Enforces u fit h done p H k (Fuse.dataPart T) ∧ T.readsFrom = rf ∧ T.readValue = val) ↔
    (∀ r, P.access r = .read → P.access (rf r) = .write ∧ P.address (rf r) = P.address r ∧
      val r = P.writeValue (rf r) ∧ (Named u fit h done p r → rf r = X.readsFrom r)) := by
  intro P X
  constructor
  · rintro ⟨T,ok,obs,edges,rfl,rfl⟩ r rd
    exact ⟨ok.rfIsWrite rd,ok.rfSameAddress rd,ok.valueAgreement rd,
      namedRead u fit h done fixed0 g ok edges obs r rd⟩
  intro choices
  obtain ⟨ok,values,edges,_⟩ := ownMixed u fit h done fixed0 g k
  refine ⟨{ X with readsFrom := rf, readValue := val },
    chooseReads ok (mixedInert u fit h done fixed0 g k) rf val choices,?_,edges,rfl,rfl⟩
  intro r get tick
  have rd : P.access (.inr r) = .read := _root_.W2.Mask.rd.mpr ⟨⟨tick,.inr get⟩,Pulse.rd.mpr get⟩
  have hit := (choices _ rd).2.2
  exact hit.1.trans ((congrArg P.writeValue (hit.2 True.intro)).trans
    ((ok.valueAgreement rd).symm.trans (values r get tick)))

theorem mixedOutput {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (ok : Consistent (joinedP H k) T) (edges : Enforces u fit h done p H k (Fuse.dataPart T))
    {d : D} (x : Visit v d n) (f : F) (w : Carrier model0 p) (a : Nat) :
    let out := emitter model0 p x f
    let host : Carrier model0 p := .inl (DHost.sample ((model0).observers.host d) x.row f)
    let queue : Carrier model0 p := .inl (queueRead model0 x.row f)
    let expected := n ≤ k ∧ w = out ∧ a = resultWord u x f
    (Read (joinedP H k) T (.inl host) (.inl w) a ↔ expected) ∧
    (Read (joinedP H k) T (.inl queue) (.inl w) a ↔ expected) := by
  have pair := alternativeOutput u fit h done fixed0 g (WireBridge.projectAt ok) edges x f w a
  exact ⟨(WireBridge.readProjected ok _ _ _).trans pair.1,
    (WireBridge.readProjected ok _ _ _).trans pair.2⟩

#assert_proof_axioms mixedSpectrum
#assert_proof_axioms mixedOutput
#print axioms mixedOutput
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
