import EVSignalStep

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 470000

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
theorem generated {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {R : Carrier model0 p → Carrier model0 p → Prop}
    (base : Generated (added model0 p (Join.guarded u h.cold p n) H) R)
    (small : ∀ i j, Small u fit h done i j → R (.inl i) (.inl j)) :
    ∀ a b, Y.cause a b → R a b := by
  have all := stretch u fit h done (R := fun i j => R (.inl i) (.inl j))
    (fun _ _ _ => base.trans _ _ _) small
  have pr : Generated (model0).source.g.p (fun i j => R (.inl i) (.inl j)) :=
    restrictJoin (Q := (model0).source.g.p) (R := R)
      (J := Channel.Image p (model0).source) (N := Inspects) (f := H)
      (P := ordered (EveningC.SerialCut.program (_root_.W2.Stream.trace u.bytes h.cold p))
        (Join.guarded u h.cold p n)) base
  have left := sufficient u fit h done (R := fun i j => R (.inl i) (.inl j)) pr all
  intro a b ca
  have path := explain fixed0 g ((g.full n).mpr (Nat.le_refl _) _) ca
  clear ca
  induction path with
  | @edge i j e =>
    rcases e.2.2 with ins|given
    · exact base.direct _ _ (.inr ins)
    cases i <;> cases j
    · exact left _ _ given
    all_goals exact False.elim given
  | join _ _ l r => exact base.trans _ _ _ l r

#assert_proof_axioms generated
#print axioms generated
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
