import EVTogether
import EVChoices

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

/-- An address family on mixed events. All control reads are anchored
by the observed ledger. The data summand excludes only raw ingress. -/
def Named (p : Posting v) : Carrier model0 p ⊕ Node → Prop :=
  Sum.elim (Joined model0 p (Exposed u fit h done)) (fun _ => True)

theorem mixedRead {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (ok : Consistent (joinedP H k) T) (edges : Enforces u fit h done p H k (Fuse.dataPart T))
    (a : Carrier model0 p) (seen : visible0 a)
    (rd : (dataP H k).access a = .read) :
    T.readsFrom (.inl a) = .inl (Y.readsFrom a) ∧ T.readValue (.inl a) = Y.readValue a := by
  have data := (readBack u fit h done fixed0 g (WireBridge.projectAt ok) edges).2 a seen rd
  exact ⟨(WireBridge.rfAt ok rd).trans (congrArg Sum.inl data.1),data.2⟩

theorem namedRead {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (ok : Consistent (joinedP H k) T) (edges : Enforces u fit h done p H k (Fuse.dataPart T))
    (values : Observed v n k T) (a : Carrier model0 p ⊕ Node)
    (rd : (joinedP H k).access a = .read) (seen : Named u fit h done p a) :
    T.readsFrom a = (joinedY H Y k).readsFrom a := by
  cases a with
  | inl r => exact (mixedRead u fit h done fixed0 g ok edges r seen rd).1
  | inr r =>
    have bits : Pulse.live v n k r ∧ (Pulse.code v n).access r = .read :=
      _root_.W2.Mask.rd.mp rd
    have get := Pulse.rd.mp bits.2
    exact ((WireBridge.restoreAt get bits.1.1 ok).mpr (values _ get bits.1.1)).source

theorem mixedInert {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (k : Nat)
    (a : Carrier model0 p ⊕ Node) (rd : (joinedP H k).access a = .read)
    (out : ¬ Named u fit h done p a) :
    ¬ (joinedP H k).acquire a ∧ ∀ b, (joinedP H k).access b = .write →
      (joinedP H k).address b = (joinedP H k).address a →
      ¬ (joinedY H Y k).cause b a ∧ ¬ (joinedY H Y k).cause a b := by
  cases a with
  | inr r => exact False.elim (out True.intro)
  | inl r =>
    have plain := inertAt u fit h done g k r rd out
    refine ⟨plain.1,?_⟩
    rintro (w|z) wr same
    · have loc : (dataP H k).address w = (dataP H k).address r := Sum.inl.inj same
      have quiet := plain.2 w wr loc
      have before := (canonicalExecution fixed0 g).conflicts
      have read0 := (_root_.W2.Mask.rd.mp (show (dataP H k).access r = .read from rd)).2
      have write0 := (_root_.W2.Mask.wr.mp (show (dataP H k).access w = .write from wr)).2
      exact ⟨fun hit => quiet.1 ((before k w r ⟨loc,.inl ⟨write0,.inl read0⟩⟩).mp hit),
        fun hit => quiet.2 ((before k r w ⟨loc.symm,.inr ⟨read0,write0⟩⟩).mp hit)⟩
    cases same

#assert_proof_axioms mixedRead
#assert_proof_axioms namedRead
#assert_proof_axioms mixedInert
#print axioms mixedInert
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
