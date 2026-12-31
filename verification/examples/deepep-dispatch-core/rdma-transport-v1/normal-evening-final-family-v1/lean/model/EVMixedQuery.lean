import EVMixedReads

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

def Reports (p : Posting v) (f : Checks p → (model0).source.g.E)
    (X : Execution (Carrier model0 p) Nat) (k : Nat)
    (T : Execution (Carrier model0 p ⊕ Node) Nat)
    (d : D) (r : R) (s : S) (t j : Nat) :=
  ∃ x : Visit v d n, x.row.r = r ∧ originKey x = (s,t) ∧ number x = j ∧
    Inspected model0 p f X x ∧
    (∀ y : Visit v d n, y.row.r = r → (originKey y = (s,t) ∨ number y = j) → y = x) ∧
    ∀ field, let P := cutP (WireBridge.code model0 p f) (WireBridge.slice model0 p k)
             let src : Carrier model0 p ⊕ Node := Sum.inl (emitter model0 p x field)
             let a := outputWord u d r s t field
             reconstruct model0 p (Fuse.dataPart T) x field = a ∧
             Read P T (.inl (.inl (DHost.sample ((model0).observers.host d) x.row field))) src a ∧
             Read P T (.inl (.inl (queueRead model0 x.row field))) src a

/-- Values of the control-word reads need not be given for this result. -/
theorem mixedQuery {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (g : Resolved model0 p H Y) (ok : Consistent (joinedP H k) T) (edges : Enforces u fit h done p H k (Fuse.dataPart T)) (d : D) (r : R) (s : S) (t j : Nat) :
    n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔ Reports u fit h done p H Y k T d r s t j := by
  refine (queryAt u fit h done g (WireBridge.projectAt ok) edges d r s t j).trans ?_
  constructor
  · rintro ⟨x,a,b,c,inspect0,unique,facts⟩
    exact ⟨x,a,b,c,inspect0,unique,fun f => ⟨(facts f).1,
      (WireBridge.readProjected ok _ _ _).mpr (facts f).2.1,
      (WireBridge.readProjected ok _ _ _).mpr (facts f).2.2⟩⟩
  rintro ⟨x,a,b,c,inspect0,unique,facts⟩
  exact ⟨x,a,b,c,inspect0,unique,fun f => ⟨(facts f).1,
    (WireBridge.readProjected ok _ _ _).mp (facts f).2.1,
    (WireBridge.readProjected ok _ _ _).mp (facts f).2.2⟩⟩

theorem allWriters {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (ok : Consistent (joinedP H k) T) (edges : Enforces u fit h done p H k (Fuse.dataPart T))
    {d : D} (x : Visit v d n) (f : F) (w : Carrier model0 p ⊕ Node) (a : Nat) :
    let host : Carrier model0 p := .inl (DHost.sample ((model0).observers.host d) x.row f)
    let queue : Carrier model0 p := .inl (queueRead model0 x.row f)
    let expected := n ≤ k ∧ w = .inl (emitter model0 p x f) ∧ a = resultWord u x f
    (Read (joinedP H k) T (.inl host) w a ↔ expected) ∧
    (Read (joinedP H k) T (.inl queue) w a ↔ expected) := by
  cases w with
  | inl w =>
    have pair := mixedOutput u fit h done fixed0 g ok edges x f w a
    simpa only [Sum.inl.injEq] using pair
  | inr w =>
    intro host queue expected
    have no (r : Carrier model0 p) : Read (joinedP H k) T (.inl r) (.inr w) a ↔ expected := by
      refine ⟨fun hit => ?_,fun e => ?_⟩
      · cases hit.same
      · cases e.2.1
    exact ⟨no host,no queue⟩

#assert_proof_axioms mixedQuery
#assert_proof_axioms allWriters
#print axioms allWriters
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
