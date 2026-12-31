import EVReadBack
import EVDirection
import EVInspection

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

open EveningC (Read readOf)

theorem regularAt {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) (k : Nat) :
    Regular (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) (cutY Y (msk k)) visible0 := by
  obtain ⟨co,comm⟩ := nativeSerial u fit h done
  obtain ⟨total,writes⟩ := joinSerial fixed0 g co comm
  have cut := g.actual.restriction k
  have backs := (_root_.W2.Mask.exactRestriction g.actual.valid).mp cut
  obtain ⟨lt,comes⟩ := restrict g.actual.valid total writes backs
  exact ⟨cut,lt,comes,keyAddress u fit h done g⟩

theorem sameConflicts {Z : Execution (Carrier model0 p) Nat} {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z) (edges : Enforces u fit h done p H k Z)
    {a b : Carrier model0 p} (yes : visible0 b) (hit : conflict (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) a b) :
    Z.cause a b ↔ (cutY Y (msk k)).cause a b :=
  reflectConflict (regularAt u fit h done fixed0 g k) ok
    ((preserves u fit h done fixed0 g ok).mpr edges) hit yes

theorem readIff {Z : Execution (Carrier model0 p) Nat} {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z) (edges : Enforces u fit h done p H k Z)
    {r : Carrier model0 p} (yes : visible0 r) (w : Carrier model0 p) (a : Nat) :
    Read (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z r w a ↔
      Read (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) (cutY Y (msk k)) r w a := by
  have agrees := (readBack u fit h done fixed0 g ok edges).2 r yes
  constructor
  · intro now
    obtain ⟨rf,value⟩ := agrees now.read
    have dir := (sameConflicts u fit h done fixed0 g ok edges yes
      ⟨now.same,.inl ⟨now.write,.inl now.read⟩⟩).mp now.earlier
    exact readOf (g.actual.restriction k) now.read dir
      (rf.symm.trans now.source) (value.symm.trans now.loaded)
  intro old
  obtain ⟨rf,value⟩ := agrees old.read
  have dir := (preserves u fit h done fixed0 g ok).mpr edges w r old.earlier
  exact readOf ok old.read dir (rf.trans old.source) (value.trans old.loaded)

variable {d : D}

/-- The two readers are genuine accesses, available exactly at the
completion cut. Neither a value nor an intended writer is assumed. -/
theorem alternativeOutput {Z : Execution (Carrier model0 p) Nat} {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z) (edges : Enforces u fit h done p H k Z)
    (x : Visit v d n) (f : F) (w : Carrier model0 p) (a : Nat) :
    let out := emitter model0 p x f
    let host : Carrier model0 p := .inl (DHost.sample ((model0).observers.host d) x.row f)
    let queue : Carrier model0 p := .inl (queueRead model0 x.row f)
    let expected := n ≤ k ∧ w = out ∧ a = resultWord u x f
    (Read (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z host w a ↔ expected) ∧
    (Read (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z queue w a ↔ expected) := by
  intro out host queue expected
  have over : visible0 out := by
    change Exposed u fit h done _
    unfold Exposed
    rw [SourceCells.outputRank u fit h done d x.row f]
    decide
  have both := (g.visits d x).outputs f
  have hostVisible : visible0 host := (keyAddress u fit h done g out host
    ((both.2 n).1.mpr (Nat.le_refl _)).same).mp over
  have queueVisible : visible0 queue := (keyAddress u fit h done g out queue
    ((both.2 n).2.mpr (Nat.le_refl _)).same).mp over
  have gates := (fieldAt fixed0 g x f).readback k w a
  exact ⟨(readIff u fit h done fixed0 g ok edges hostVisible w a).trans gates.1,
    (readIff u fit h done fixed0 g ok edges queueVisible w a).trans gates.2⟩

#assert_proof_axioms regularAt
#assert_proof_axioms sameConflicts
#assert_proof_axioms readIff
#assert_proof_axioms alternativeOutput
#print axioms alternativeOutput
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
