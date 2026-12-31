import EVStrictCut
import EVDetermine
import EVNativeSerial
import EVJoinSerial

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

theorem imageVisible {i : Event p} {e : (model0).source.g.E}
    (hit : Channel.Image p (model0).source i e) :
    Exposed u fit h done e := by
  obtain ⟨tag,x⟩ := e
  cases tag with
  | true => exact (by decide : 0 < 1)
  | false =>
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2)
      (SourceCells.notEarly u fit h done rfl hit)

theorem matchVisible {i : Event p} {a : Carrier model0 p}
    (hit : Match model0 p i a) : visible0 a := by
  cases a with
  | inl e => exact imageVisible u fit h done hit
  | inr x => trivial

theorem keyAddress {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p H Y)
    (a b : Carrier model0 p) (same : ((added model0 p (Join.guarded u h.cold p n) H)).address a = ((added model0 p (Join.guarded u h.cold p n) H)).address b) :
    visible0 a ↔ visible0 b := by
  let name : Carrier model0 p → (model0).source.g.E := Sum.elim id H
  have key (e : Carrier model0 p) :
      visible0 e ↔ Exposed u fit h done (name e) := by
    cases e with
    | inl i => exact Iff.rfl
    | inr x => exact ⟨fun _ => imageVisible u fit h done (g.binds x),fun _ => trivial⟩
  have eq (e : Carrier model0 p) : (model0).source.g.p.address (name e) = ((added model0 p (Join.guarded u h.cold p n) H)).address e := by
    cases e <;> rfl
  exact (key a).trans ((exposedAddress u fit h done (name a) (name b)
    ((eq a).trans (same.trans (eq b).symm))).trans (key b).symm)

/-- Same-address writes, all active read sources and all their read
values. The sole excluded address family is the ingress byte plane. -/
theorem readBack {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {Z : Execution (Carrier model0 p) Nat}
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z) (edges : Enforces u fit h done p H k Z) :
    (∀ i j, visible0 j → (Z.coherence i j ↔ (cutY Y (msk k)).coherence i j)) ∧
      ∀ r, visible0 r → (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)).access r = .read →
        Z.readsFrom r = Y.readsFrom r ∧ Z.readValue r = Y.readValue r := by
  obtain ⟨co,comm⟩ := nativeSerial u fit h done
  obtain ⟨total,writes⟩ := joinSerial fixed0 g co comm
  have cut := g.actual.restriction k
  have backs := (_root_.W2.Mask.exactRestriction g.actual.valid).mp cut
  obtain ⟨lt,comes⟩ := restrict g.actual.valid total writes backs
  exact determine cut lt comes ok ((preserves u fit h done fixed0 g ok).mpr edges)
    (keyAddress u fit h done g)

theorem forcedRead {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {Z : Execution (Carrier model0 p) Nat}
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z) (edges : Enforces u fit h done p H k Z)
    {i : Event p} {r : Carrier model0 p} (hit : Match model0 p i r)
    (live : msk k r) (rd : ((added model0 p (Join.guarded u h.cold p n) H)).access r = .read) :
    Z.readsFrom r = Y.readsFrom r ∧ Z.readValue r = Y.readValue r ∧
      Z.cause (Y.readsFrom r) r := by
  obtain ⟨source,data⟩ := (readBack u fit h done fixed0 g ok edges).2 r
    (matchVisible u fit h done hit) (_root_.W2.Mask.rd.mpr ⟨live,rd⟩)
  have earlier := SourceReads.directRead g hit rd
  exact ⟨source,data,ok.programOrderCausal ⟨g.past _ _ _
    (g.actual.valid.programOrderCausal earlier) live,live,earlier⟩⟩

theorem forcedProbe {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {Z : Execution (Carrier model0 p) Nat}
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z) (edges : Enforces u fit h done p H k Z)
    (x : Checks p) (live : msk k (.inr x)) :
    Z.readsFrom (.inr x) = .inl (H x) ∧ Z.readValue (.inr x) = Y.readValue (.inr x) ∧
      Z.cause (.inl (H x)) (.inr x) := by
  have now := forcedRead u fit h done fixed0 g ok edges (i := x.val) (r := .inr x) rfl live rfl
  rw [(Join.checkRead g.actual fixed0 g.binds g.run x).source] at now
  exact now

#assert_proof_axioms imageVisible
#assert_proof_axioms matchVisible
#assert_proof_axioms keyAddress
#assert_proof_axioms readBack
#assert_proof_axioms forcedRead
#assert_proof_axioms forcedProbe
#print axioms forcedProbe
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
