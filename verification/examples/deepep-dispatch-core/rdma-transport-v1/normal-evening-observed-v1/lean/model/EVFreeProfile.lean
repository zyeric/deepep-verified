import EVFreeSlices

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 970000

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

theorem originalField {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {U : A0} (alt : Switched (fullP H) (fullX H Y) T (who p U)) (x : Visit v d n) (f : F) (k : Nat) :
    Read (joinedP H k) (front p T k) (Q0 p x f) (E0 p x f) (resultWord u x f) ↔
      n ≤ k ∧ ¬ U d x.row.r (originKey x).1 (originKey x).2 f := by
  have edge := retainedEdge u fit h done fixed0 g alt x f k
  have now := (slices u fit h done fixed0 g alt k).2.1
  refine ⟨fun hit => edge.mp hit.earlier,fun yes => ?_⟩
  have exact0 := (fetchOnly u fit h done fixed0 g now x f).mpr (fun _ => edge.mpr yes)
  exact (exact0 _ _).mpr ⟨yes.1,rfl,rfl⟩

/-- Select a set of fields just by public source keys. Exactly the
requested queue reads take initialization, in a single full execution
whose cuts retain all host reports and control observations. -/
theorem selectedReports {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat}
    (g : Resolved model0 p H Y) {U : A0} (alt : Switched (fullP H) (fullX H Y) T (who p U))
    (d : D) (r : R) (s : S) (t j k : Nat) :
    Reports u fit h done p H Y k (front p T k) d r s t j ↔
      n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ∧ ∀ f, ¬ U d r s t f := by
  have fixed0 := g.strength.fixed
  have hit := g.recorded
  have now := (slices u fit h done fixed0 hit alt k).2.1
  rw [forThisKey u fit h done g now]
  constructor
  · rintro ⟨le,entry,edges⟩
    obtain ⟨x,rank,key,_⟩ := (inspectEntry g _ _ _ _ _).mp entry
    refine ⟨le,entry,?_⟩
    intro f
    have off := ((retainedEdge u fit h done fixed0 hit alt x f k).mp (edges x rank key f)).2
    rw [rank,key] at off
    exact off
  rintro ⟨le,entry,off⟩
  refine ⟨le,entry,?_⟩
  intro x rank key f
  apply (retainedEdge u fit h done fixed0 hit alt x f k).mpr
  refine ⟨le,?_⟩
  rw [rank,key]
  exact off f

structure Profile (a : Posting v) (f : Checks a → (model0).source.g.E)
    (X : Execution (Carrier model0 a) Nat) (U : A0) (T : Execution (EL a) Nat) : Prop where
  change : Switched (WireBridge.code model0 a f) (WireBridge.run model0 a f X) T (who a U)
  cuts : ∀ k, _root_.W2.Mask.Past T (at0 a k) ∧
    Consistent (cutP (WireBridge.code model0 a f) (at0 a k)) (front a T k) ∧ Observed v n k (front a T k) ∧
    Signals v n k (front a T k)
  host : ∀ d r s t j k, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
    HostRows u fit h done a f X k (front a T k) d r s t j
  both : ∀ d r s t j k, Reports u fit h done a f X k (front a T k) d r s t j ↔
    n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ∧ ∀ b, ¬ U d r s t b
  old : ∀ d, ∀ x : Visit v d n, ∀ b k,
    Read (cutP (WireBridge.code model0 a f) (at0 a k)) (front a T k) (Q0 a x b) (E0 a x b) (resultWord u x b) ↔
      n ≤ k ∧ ¬ U d x.row.r (originKey x).1 (originKey x).2 b
  zero : ∀ d, ∀ x : Visit v d n, ∀ b, U d x.row.r (originKey x).1 (originKey x).2 b →
    ∃ w, (WireBridge.code model0 a f).initializes w ∧ w ≠ E0 a x b ∧
      ∀ k, Read (cutP (WireBridge.code model0 a f) (at0 a k)) (front a T k) (Q0 a x b) w 0 ↔ n ≤ k

theorem profiles {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} (g : Resolved model0 p H Y) (U : A0) :
    ∃ T, Profile u fit h done p H Y U T := by
  have fixed0 := g.strength.fixed
  have r := g.recorded
  obtain ⟨T,alt⟩ := varyFields u fit h done fixed0 r U
  have stable := slices u fit h done fixed0 r alt
  exact ⟨T,alt,stable,fun _ _ _ _ _ k => hostQuery u fit h done g (stable k).2.1 _ _ _ _ _,
    selectedReports u fit h done g alt,fun _ => originalField u fit h done fixed0 r alt,
    fun _ => switchedField u fit h done fixed0 r alt⟩

#assert_proof_axioms originalField
#assert_proof_axioms selectedReports
#assert_proof_axioms profiles
#print axioms profiles
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
