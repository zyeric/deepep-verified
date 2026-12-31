import EVFreePair
import EVFreeFields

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

local notation "who" a:arg U:arg => Chosen u fit h done a U
local notation "flip" a:arg f:arg x:arg t:arg s:arg => Switched (fullP f) (fullX f x) t (who a s)

theorem varyFields {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (U : A0) : ∃ T, Switched (fullP H) (fullX H Y) T (who p U) := by
  apply switchMixed u fit h done fixed0 g
  rintro r ⟨d,x,f,eq,_⟩
  exact ⟨d,x,f,eq⟩

theorem slices {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {U : A0} (alt : Switched (fullP H) (fullX H Y) T (who p U)) (k : Nat) :
    _root_.W2.Mask.Past T (at0 p k) ∧
    Consistent (joinedP H k) (front p T k) ∧
    Observed v n k (front p T k) ∧ Signals v n k (front p T k) := by
  have main := canonicalExecution fixed0 g
  obtain ⟨past,ok⟩ := switchedCut alt (main.past k) (main.supported k)
  have obs : Observed v n k (front p T k) := by
    intro r rd tick
    exact (alt.other _ (noControl u fit h done p U r)).2
  exact ⟨past,ok,obs,seenSignals ok obs⟩

theorem fetchLive {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (x : Visit v d n) (f : F) (k : Nat) :
    (at0 p k) (Q0 p x f) ↔ n ≤ k := by
  have field := fieldAt fixed0 g x f
  have real := (field.readback k (emitter model0 p x f) (resultWord u x f)).2
  have orig := (field.readback n _ _).2.mpr ⟨Nat.le_refl _,rfl,rfl⟩
  have full := Join.fullProgram fixed0 p (Join.guarded u h.cold p n) H Y (Nat.le_refl n)
  rw [full.1,full.2] at orig
  exact (retained_iff (g.actual.restriction k) orig).symm.trans
    (real.trans ⟨And.left,fun le => ⟨le,rfl,rfl⟩⟩)

theorem retainedEdge {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {U : A0} (alt : Switched (fullP H) (fullX H Y) T (who p U)) (x : Visit v d n) (f : F) (k : Nat) :
    (front p T k).cause (E0 p x f) (Q0 p x f) ↔
      n ≤ k ∧ ¬ U d x.row.r (originKey x).1 (originKey x).2 f := by
  obtain ⟨_,_,_,old⟩ := pairMixed u fit h done fixed0 g x f
  have before := (switchedSource alt old.source old.earlier).trans
    (not_congr (chosenField u fit h done fixed0 g U x f))
  have gate := fetchLive u fit h done fixed0 g x f k
  refine ⟨fun e => ⟨gate.mp e.2.1,before.mp e.2.2⟩,?_⟩
  rintro ⟨le,off⟩
  have live := gate.mpr le
  exact ⟨(canonicalExecution fixed0 g).past k _ _ old.earlier live,live,before.mpr off⟩

theorem switchedField {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {U : A0} (alt : Switched (fullP H) (fullX H Y) T (who p U)) (x : Visit v d n) (f : F)
    (yes : U d x.row.r (originKey x).1 (originKey x).2 f) :
    ∃ w, (fullP H).initializes w ∧ w ≠ E0 p x f ∧
      ∀ k, Read (joinedP H k) (front p T k) (Q0 p x f) w 0 ↔ n ≤ k := by
  have member0 := (chosenField u fit h done fixed0 g U x f).mpr yes
  obtain ⟨w,init,diff,read⟩ := switchedZero alt member0
  obtain ⟨_,_,_,old⟩ := pairMixed u fit h done fixed0 g x f
  rw [old.source] at diff
  exact ⟨w,init,diff,fun k => (retained_iff (slices u fit h done fixed0 g alt k).2.1 read).trans
    (fetchLive u fit h done fixed0 g x f k)⟩

#assert_proof_axioms varyFields
#assert_proof_axioms slices
#assert_proof_axioms fetchLive
#assert_proof_axioms retainedEdge
#assert_proof_axioms switchedField
#print axioms switchedField
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
