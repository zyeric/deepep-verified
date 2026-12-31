import EVAlternative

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
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "norm0" => Original.normalized b0 (Entrance.run b0) (standard b0)
local notation "initial0" => W2PO.Sparse.initial b0 (Entrance.run b0) size0 (standard b0) (calls b0)
local notation "first0" => DeviceView.inventory end0 initial0 0
local notation "last0" => DeviceView.inventory end0 (DeviceView.add end0 initial0 0) 1
local notation "sparse0" => W2PO.Sparse.sparse norm0

local notation "msk" => Live model0 p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "visible0" => Joined model0 p (Exposed u fit h done)
local notation "rank0" => W2.Full.rank fit h done cells0

open EveningC (Read)
open CommVerify.DeepEP.Normal (Use XWord)
variable {d : D}

theorem alternativeValue {Z : Execution (Carrier model0 p) Nat} {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z) (edges : Enforces u fit h done p H k Z)
    (x : Visit v d n) (finished : x.clock.finish < k) (f : F) :
    reconstruct model0 p Z x f = resultWord u x f := by
  let mem (s : Direct.Stage) : Channel.Port v n := ⟨d,x,.data s⟩
  have slots (t : Use) :
      Z.readValue (node model0 p x (.slot t)) = Y.readValue (node model0 p x (.slot t)) :=
    (forcedRead u fit h done fixed0 g ok edges
      (i := (mem (.slot t)).rd p) (r := node model0 p x (.slot t)) (Channel.Image.rd (mem (.slot t)))
      ((nodeGate fixed0 p x (.slot t) k).mpr finished)
      (readDevice x (.slot t) (model0).source).read).2.1
  have tiles (w : XWord) :
      Z.readValue (node model0 p x (.tile w)) = Y.readValue (node model0 p x (.tile w)) :=
    (forcedRead u fit h done fixed0 g ok edges
      (i := (mem (.tile w)).rd p) (r := node model0 p x (.tile w)) (Channel.Image.rd (mem (.tile w)))
      ((nodeGate fixed0 p x (.tile w) k).mpr finished)
      (readDevice x (.tile w) (model0).source).read).2.1
  refine Eq.trans ?_ (rebuilt x g f)
  have bytes (t : Use) : octet Z (node model0 p x (.slot t)) = octet Y (node model0 p x (.slot t)) := by
    funext i
    unfold octet
    rw [slots]
  simp only [reconstruct,bytes,tiles]

/-- At any independent cut reading the output, the program alone
determines all keys, indices, both returned values and their sources.
Even the calculation from the alternative operands agrees. -/
theorem queryAt {Z : Execution (Carrier model0 p) Nat} {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Resolved model0 p H Y)
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z) (edges : Enforces u fit h done p H k Z)
    (d : D) (r : R) (s : S) (t j : Nat) :
    n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
    ∃ x : Visit v d n, x.row.r = r ∧ originKey x = (s,t) ∧ number x = j ∧
      Inspected model0 p H Y x ∧
      (∀ y : Visit v d n, y.row.r = r → (originKey y = (s,t) ∨ number y = j) → y = x) ∧
      ∀ f, let P := cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)
           let out := emitter model0 p x f
           let a := outputWord u d r s t f
           reconstruct model0 p Z x f = a ∧
           Read P Z (.inl (DHost.sample ((model0).observers.host d) x.row f)) out a ∧
           Read P Z (.inl (queueRead model0 x.row f)) out a := by
  have fixed0 := g.strength.fixed
  constructor
  · rintro ⟨le,entry⟩
    obtain ⟨x,rank,key,num,inspected,one,_⟩ := (inspectEntry g _ _ _ _ _).mp entry
    refine ⟨x,rank,key,num,inspected,one,?_⟩
    intro f P out a
    have value : resultWord u x f = a := by
      unfold resultWord
      rw [rank,key]
    have pair := alternativeOutput u fit h done fixed0 g.recorded ok edges x f out a
    have completed := Nat.lt_of_lt_of_le x.line.ended le
    exact ⟨(alternativeValue u fit h done fixed0 g.recorded ok edges x completed f).trans value,
      pair.1.mpr ⟨le,rfl,value.symm⟩,pair.2.mpr ⟨le,rfl,value.symm⟩⟩
  rintro ⟨x,rank,key,num,inspected,_,values⟩
  have hit := (values .domain).2.1
  have gate := (alternativeOutput u fit h done fixed0 g.recorded ok edges x .domain _ _).1.mp hit
  exact ⟨gate.1,(g.rows.indexed d r s t j).mpr ⟨x,rank,key,num,inspected.row⟩⟩

#assert_proof_axioms alternativeValue
#assert_proof_axioms queryAt
#print axioms queryAt
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
