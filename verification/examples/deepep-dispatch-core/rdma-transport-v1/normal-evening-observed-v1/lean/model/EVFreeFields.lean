import EVFreeSite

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

local notation "Q0" a:arg x:arg f:arg => fetchAt u fit h done a x f
local notation "E0" a:arg x:arg f:arg => deliveredAt u fit h done a x f
variable {d : D}

local notation "fullP" a:arg => WireBridge.code model0 p a
local notation "fullX" a:arg b:arg => WireBridge.run model0 p a b
local notation "EL" a:arg => Carrier model0 a ⊕ Node

local notation "at0" a:arg l:arg => WireBridge.slice model0 a l
local notation "front" a:arg x:arg l:arg => cutY x (WireBridge.slice model0 a l)
local notation "A0" => D → R → S → Nat → F → Prop

/-- The selection is indexed by public keys, not the existence of
particular causes or results in a putative counterexample. -/
def Chosen (a : Posting v) (U : A0) (r : EL a) :=
  ∃ d, ∃ x : Visit v d n, ∃ f, r = Q0 a x f ∧
    U d x.row.r (originKey x).1 (originKey x).2 f

theorem fetchIdentity {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {d' : D} (x : Visit v d n) (y : Visit v d' n) (f b : F) :
    Q0 p x f = Q0 p y b ↔
      d = d' ∧ x.row.r = y.row.r ∧ originKey x = originKey y ∧ f = b := by
  constructor
  · intro eq
    have src := (Join.deviceRead g.actual (queueNames model0 x.row f).2.1).same
    have dst := (Join.deviceRead g.actual (queueNames model0 y.row b).2.1).same
    have same : (Sum.inl (queueRead model0 x.row f) : Carrier model0 p) =
        .inl (queueRead model0 y.row b) := Sum.inl.inj eq
    exact (alias_iff fixed0 H x y f b).mp
      (src.trans ((congrArg (WireBridge.base model0 p H).address same).trans dst.symm))
  rintro ⟨rfl,rr,key,rfl⟩
  rw [sameVisit x y rr (.inl key)]

theorem chosenField {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (U : A0) (x : Visit v d n) (f : F) :
    Chosen u fit h done p U (Q0 p x f) ↔ U d x.row.r (originKey x).1 (originKey x).2 f := by
  constructor
  · rintro ⟨e,y,t,eq,yes⟩
    obtain ⟨same,rr,key,slot⟩ := (fetchIdentity u fit h done fixed0 g x y f t).mp eq
    subst e t
    rw [rr,key]
    exact yes
  exact fun yes => ⟨d,x,f,rfl,yes⟩

theorem noControl (p : Posting v) (U : A0) (r : Node) :
    ¬ Chosen u fit h done p U (.inr r) := by
  rintro ⟨_,_,_,eq,_⟩
  cases eq

theorem noMarked (p : Posting v) (U : A0) {i : Event p} {a : Carrier model0 p}
    (hit : Match model0 p i a) : ¬ Chosen u fit h done p U (.inl a) := by
  rintro ⟨e,y,f,eq,_⟩
  have same : a = .inl (queueRead model0 y.row f) := Sum.inl.inj eq
  subst a
  exact queueUnmarked u fit h done y f i hit

#assert_proof_axioms fetchIdentity
#assert_proof_axioms chosenField
#assert_proof_axioms noControl
#assert_proof_axioms noMarked
#print axioms noMarked
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
