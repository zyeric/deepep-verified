import EVFreeSite
import EVFreeFetch
import EVFreeRestrict

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 960000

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

theorem pairMixed {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (x : Visit v d n) (f : F) :
    ∃ init, FetchPair (fullP H) (Q0 p x f) (E0 p x f) init ∧
      (fullX H Y).cause init (E0 p x f) ∧
      Read (fullP H) (fullX H Y) (Q0 p x f) (E0 p x f) (resultWord u x f) := by
  obtain ⟨init,pair,earlier⟩ := queuePair u fit h done fixed0 g x f
  obtain ⟨plain,first⟩ := noQueuePredecessor u fit h done fixed0 g x f
  have field := fieldAt fixed0 g x f
  have old := (field.readback n _ _).2.mpr ⟨Nat.le_refl _,rfl,rfl⟩
  have full := Join.fullProgram fixed0 p (Join.guarded u h.cold p n) H Y (Nat.le_refl n)
  rw [full.1, full.2] at old
  refine ⟨.inl init,?_,.one earlier,WireBridge.dataRead old⟩
  refine ⟨⟨pair.site.rd,plain,first,?_⟩,pair.stored,pair.regular,congrArg Sum.inl pair.output,
    pair.zero,pair.initial,congrArg Sum.inl pair.old,pair.value,?_⟩
  · obtain ⟨w,wt,initial,addr,val,one⟩ := pair.site.zero
    refine ⟨.inl w,wt,initial,congrArg Sum.inl addr,val,?_⟩
    rintro (a|a) initial0 key
    · exact congrArg Sum.inl (one a initial0 (Sum.inl.inj key))
    cases key
  rintro (a|a) wt key
  · exact (pair.allWrites a wt (Sum.inl.inj key)).imp (congrArg Sum.inl) (congrArg Sum.inl)
  cases key

theorem pairAt {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (x : Visit v d n) (f : F) (le : n ≤ k) :
    ∃ w, FetchPair (joinedP H k) (Q0 p x f) (E0 p x f) w ∧
      (joinedY H Y k).cause w (E0 p x f) ∧
      Read (joinedP H k) (joinedY H Y k) (Q0 p x f) (E0 p x f) (resultWord u x f) := by
  obtain ⟨w,pair,earlier⟩ := cutQueuePair u fit h done fixed0 g x f le
  have site := mixedSite u fit h done fixed0 g le x f
  have all := (Join.full_iff fixed0 p k).mpr le
  have old := ((fieldAt fixed0 g x f).readback k _ _).2.mpr ⟨le,rfl,rfl⟩
  refine ⟨.inl w,?_,⟨all w,all (emitter model0 p x f),.one earlier⟩,WireBridge.dataReadAt k old⟩
  refine ⟨site,pair.stored,pair.regular,congrArg Sum.inl pair.output,pair.zero,
    pair.initial,congrArg Sum.inl pair.old,pair.value,?_⟩
  rintro (a|a) wt key
  · exact (pair.allWrites a wt (Sum.inl.inj key)).imp (congrArg Sum.inl) (congrArg Sum.inl)
  cases key

def Queues (a : Posting v) (U : EL a → Prop) :=
  ∀ r, U r → ∃ d, ∃ x : Visit v d n, ∃ f, r = Q0 a x f

theorem switchMixed {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (U : EL p → Prop) (only : Queues u fit h done p U) :
    ∃ T, Switched (fullP H) (fullX H Y) T U := by
  apply acrossSwitches (canonicalExecution fixed0 g).full
  intro r yes
  obtain ⟨d,x,f,eq⟩ := only _ yes
  subst r
  obtain ⟨w,pair,earlier,read⟩ := pairMixed u fit h done fixed0 g x f
  rw [read.source]
  exact ⟨w,pair,earlier,read.earlier⟩

#assert_proof_axioms pairMixed
#assert_proof_axioms pairAt
#assert_proof_axioms switchMixed
#print axioms switchMixed
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
