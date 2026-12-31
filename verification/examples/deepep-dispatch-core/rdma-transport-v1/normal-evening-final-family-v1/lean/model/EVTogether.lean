import EVSame
import EVWireNeed
import EVStrictCut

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

/-- The first equivalence does not assume observations on either side.
It identifies just the residual data edges and required control edges. -/
theorem together {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (ok : Consistent (joinedP H k) T) :
    (∀ a b, (joinedY H Y k).cause a b → T.cause a b) ↔
      Enforces u fit h done p H k (Fuse.dataPart T) ∧ Signals v n k T :=
  (wireNeed fixed0 g ok).trans (and_congr (preserves u fit h done fixed0 g
    (WireBridge.projectAt ok)) Iff.rfl)

theorem residualOnly {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (ok : Consistent (joinedP H k) T)
    (values : Observed v n k T) :
    (∀ a b, (joinedY H Y k).cause a b → T.cause a b) ↔
      Enforces u fit h done p H k (Fuse.dataPart T) :=
  (together u fit h done fixed0 g ok).trans
    ⟨And.left,fun e => ⟨e,seenSignals ok values⟩⟩

theorem ownMixed {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (k : Nat) :
    let X := joinedY H Y k
    Consistent (joinedP H k) X ∧ Observed v n k X ∧
      Enforces u fit h done p H k (Fuse.dataPart X) ∧ Signals v n k X := by
  intro X
  have ok : Consistent (joinedP H k) X := (canonicalExecution fixed0 g).cuts k
  exact ⟨ok,fun _ _ _ => rfl,(together u fit h done fixed0 g ok).mp (fun _ _ => id)⟩

theorem minimalMixed {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (k : Nat) (a b : Carrier model0 p ⊕ Node) :
    (joinedY H Y k).cause a b ↔
      ∀ T, Consistent (joinedP H k) T → Observed v n k T →
        Enforces u fit h done p H k (Fuse.dataPart T) → T.cause a b := by
  obtain ⟨ok,values,edges,_⟩ := ownMixed u fit h done fixed0 g k
  exact ⟨fun hit _ good obs keep =>
    (residualOnly u fit h done fixed0 g good obs).mpr keep a b hit,fun all => all _ ok values edges⟩

#assert_proof_axioms together
#assert_proof_axioms residualOnly
#assert_proof_axioms ownMixed
#assert_proof_axioms minimalMixed
#print axioms minimalMixed
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
