import EVFreeTable
import EVFetchSite

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 920000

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

noncomputable def fetchAt (a : Posting v) {d : D} (x : Visit v d n) (f : F) : Carrier model0 a ⊕ Node :=
  .inl (.inl (queueRead model0 x.row f))

noncomputable def deliveredAt (a : Posting v) {d : D} (x : Visit v d n) (f : F) : Carrier model0 a ⊕ Node :=
  .inl (emitter model0 a x f)

local notation "Q0" a:arg x:arg f:arg => fetchAt u fit h done a x f
local notation "E0" a:arg x:arg f:arg => deliveredAt u fit h done a x f
variable {d : D}

theorem noUsedRead {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {r : Node} {a : Carrier model0 p} (hit : WireBridge.UsedAt model0 p H r a) :
    (WireBridge.base model0 p H).access a ≠ .read := by
  have no (x : Checks p) :
      (WireBridge.base model0 p H).access (.inl (H x)) ≠ .read := by
    obtain ⟨_,_,_,wr,_⟩ := checkStore fixed0 g.binds g.run x
    intro rd
    exact (by decide : Access.write ≠ Access.read) (wr.symm.trans rd)
  cases hit with
  | reserve => exact no _
  | send => exact no _
  | room x t =>
    intro rd
    have wr := (readDevice x (.slot t) (model0).source).write
    exact (by decide : Access.write ≠ Access.read) (wr.symm.trans rd)
  | consume x => exact (by decide : Access.other ≠ Access.read)

theorem noQueuePredecessor {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (x : Visit v d n) (f : F) :
    ¬ (WireBridge.code model0 p H).acquire (Q0 p x f) ∧
    ∀ a, ¬ (WireBridge.code model0 p H).programOrder a (Q0 p x f) := by
  have site := queueSite u fit h done H x f
  refine ⟨site.plain,?_⟩
  rintro (a|r) step
  · exact site.first a step
  change WireBridge.observe model0 p H r (.inl (queueRead model0 x.row f)) at step
  exact noUsedRead u fit h done fixed0 g step.2.2 site.rd

theorem mixedSite {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (complete : n ≤ k)
    (x : Visit v d n) (f : F) : FetchSite (joinedP H k) (Q0 p x f) := by
  have site := queueSite u fit h done H x f
  obtain ⟨plain,none⟩ := noQueuePredecessor u fit h done fixed0 g x f
  obtain ⟨w,wr,init,addr,value,one⟩ := site.zero
  have all := (Join.full_iff fixed0 p k).mpr complete
  refine ⟨_root_.W2.Mask.rd.mpr ⟨all (.inl (queueRead model0 x.row f)),site.rd⟩,fun hit => plain hit.2,
    fun a step => none a step.2.2,.inl w,
    _root_.W2.Mask.wr.mpr ⟨all w,wr⟩,⟨all w,init⟩,congrArg Sum.inl addr,value,?_⟩
  rintro (a|a) yes key
  · exact congrArg Sum.inl (one a yes.2 (Sum.inl.inj key))
  cases key

#assert_proof_axioms noUsedRead
#assert_proof_axioms noQueuePredecessor
#assert_proof_axioms mixedSite
#print axioms mixedSite
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
