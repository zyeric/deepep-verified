import EVFreeHost
import EVFreeMatch

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 850000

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

/-- The host is a mapped read. No agreement on control values, queue
fetches, ingress RF or supplementary data order is needed. -/
theorem hostOnly {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (ok : Consistent (joinedP H k) T)
    {d : D} (x : Visit v d n) (f : F) (w : Carrier model0 p ⊕ Node) (a : Nat) :
    Read (joinedP H k) T (.inl (.inl (DHost.sample ((model0).observers.host d) x.row f))) w a ↔
      n ≤ k ∧ w = .inl (emitter model0 p x f) ∧ a = resultWord u x f := by
  cases w with
  | inr q =>
    constructor
    · intro e
      cases e.same
    · intro e
      cases e.2.1
  | inl w =>
    rw [WireBridge.readProjected ok,Sum.inl.injEq]
    exact freeHost fixed0 g (WireBridge.projectAt ok) x f w a

def HostRows (p : Posting v) (f : Checks p → (model0).source.g.E)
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
             Read P T (.inl (.inl (DHost.sample ((model0).observers.host d) x.row field))) src a

theorem hostQuery {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat} (g : Resolved model0 p H Y) (ok : Consistent (joinedP H k) T)
    (d : D) (r : R) (s : S) (t j : Nat) :
    n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔ HostRows u fit h done p H Y k T d r s t j := by
  have fixed0 := g.strength.fixed
  constructor
  · rintro ⟨le,entry⟩
    obtain ⟨x,rank,key,num,inspected,one,_⟩ := (inspectEntry g _ _ _ _ _).mp entry
    refine ⟨x,rank,key,num,inspected,one,?_⟩
    intro f P src a
    have value : resultWord u x f = a := by
      unfold resultWord
      rw [rank,key]
    have finished := Nat.lt_of_lt_of_le x.line.ended le
    exact ⟨(freeValue fixed0 g.recorded (WireBridge.projectAt ok) x finished f).trans value,
      (hostOnly u fit h done fixed0 g.recorded ok x f src a).mpr ⟨le,rfl,value.symm⟩⟩
  rintro ⟨x,rank,key,num,inspected,_,values⟩
  have ended := (hostOnly u fit h done fixed0 g.recorded ok x .domain _ _).mp (values .domain).2
  exact ⟨ended.1,(g.rows.indexed d r s t j).mpr ⟨x,rank,key,num,inspected.row⟩⟩

/-- The second observer is a separate physical event. This is the exact
single-field condition for its entire positive and negative Read table. -/
theorem fetchOnly {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (ok : Consistent (joinedP H k) T)
    {d : D} (x : Visit v d n) (f : F) :
    (∀ w a, Read (joinedP H k) T (.inl (.inl (queueRead model0 x.row f))) w a ↔
      n ≤ k ∧ w = .inl (emitter model0 p x f) ∧ a = resultWord u x f) ↔
      (n ≤ k → T.cause (.inl (emitter model0 p x f)) (.inl (.inl (queueRead model0 x.row f)))) := by
  constructor
  · exact fun all le => ((all _ _).mpr ⟨le,rfl,rfl⟩).earlier
  intro edge w a
  cases w with
  | inr q =>
    constructor
    · intro e
      cases e.same
    · intro e
      cases e.2.1
  | inl w =>
    rw [WireBridge.readProjected ok,Sum.inl.injEq]
    exact (freeQueue fixed0 g (WireBridge.projectAt ok) x f).mpr edge w a

#assert_proof_axioms hostOnly
#assert_proof_axioms hostQuery
#assert_proof_axioms fetchOnly
#print axioms fetchOnly
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
