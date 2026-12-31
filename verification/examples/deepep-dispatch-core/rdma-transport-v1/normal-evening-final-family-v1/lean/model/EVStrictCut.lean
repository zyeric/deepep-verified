import EVStructural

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

/-- The additional contract is expressed on the cut program alone.
No use of the reference cause, reads-from, coherence or read-value fields.
The coverage request is only on live endpoints; skip everything which
is already a path of direct PO or singleton synchronizations. -/
def Needed (p : Posting v) (f : Checks p → (model0).source.g.E) (k : Nat)
    (i j : (model0).source.g.E) :=
  Live model0 p k (.inl i) ∧ Live model0 p k (.inl j) ∧ Small u fit h done i j ∧
    ¬ Chain (Given (cutP (added model0 p (Join.guarded u h.cold p n) f)
      (Live model0 p k))) (.inl i) (.inl j)

def Enforces (p : Posting v) (f : Checks p → (model0).source.g.E) (k : Nat)
    (Z : Execution (Carrier model0 p) Nat) :=
  ∀ i j, Needed u fit h done p f k i j → Z.cause (.inl i) (.inl j)

def LocalStep (p : Posting v) (f : Checks p → (model0).source.g.E) (k : Nat)
    (a b : Carrier model0 p) :=
  Given (cutP (added model0 p (Join.guarded u h.cold p n) f) (Live model0 p k)) a b ∨
    ∃ i j, a = .inl i ∧ b = .inl j ∧ Needed u fit h done p f k i j

theorem flatSound {H : Checks p → (model0).source.g.E}
    {a b : Carrier model0 p} {Z : Execution (Carrier model0 p) Nat}
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z) (edges : Enforces u fit h done p H k Z)
    (path : Chain (LocalStep u fit h done p H k) a b) : Z.cause a b := by
  induction path with
  | edge e =>
    rcases e with direct|⟨i,j,rfl,rfl,h0⟩
    · exact fromGiven ok (.edge direct)
    exact edges i j h0
  | join _ _ l r => exact ok.causeTrans l r

theorem owns {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p H Y) (k : Nat) :
    Enforces u fit h done p H k (cutY Y (msk k)) :=
  fun i j e => ⟨e.1,e.2.1,(g.actual.physical i j).mpr
    (holds u fit h done (SourceNative.subset u fit h done e.2.2.1))⟩

theorem flatten {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (k : Nat) (a b : Carrier model0 p) :
    (cutY Y (msk k)).cause a b ↔ Chain (LocalStep u fit h done p H k) a b := by
  refine ⟨?_,flatSound u fit h done (g.actual.restriction k) (owns u fit h done g k)⟩
  intro hit
  have live := hit.2.1
  have path := (structural u fit h done fixed0 g _ _).mp hit.2.2
  clear hit
  induction path with
  | @edge a b edge =>
    have l := g.past k a b (stepSound u fit h done g (.edge edge)) live
    rcases edge with e|⟨i,j,rfl,rfl,small⟩
    · exact .edge (.inl (privateOnCut l live e))
    by_cases known : Chain (Given (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k))) (.inl i) (.inl j)
    · exact known.enlarge (fun _ _ e => .inl e)
    exact .edge (.inr ⟨i,j,rfl,rfl,l,live,small,known⟩)
  | join _ tail left right =>
    exact .join (left (g.past _ _ _ (stepSound u fit h done g tail) live)) (right live)

/-- Z can be any execution of this restricted program, including a run
with no declared parent. All RF, read values and coherence are left open. -/
theorem preserves {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {Z : Execution (Carrier model0 p) Nat}
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z) :
    (∀ a b, (cutY Y (msk k)).cause a b → Z.cause a b) ↔ Enforces u fit h done p H k Z :=
  ⟨fun all i j need => all _ _ (owns u fit h done g k i j need),
    fun edges a b hit => flatSound u fit h done ok edges
      ((flatten u fit h done fixed0 g k a b).mp hit)⟩

theorem least {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (k : Nat) (a b : Carrier model0 p) :
    (cutY Y (msk k)).cause a b ↔
      ∀ Z, Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (msk k)) Z → Enforces u fit h done p H k Z → Z.cause a b :=
  ⟨fun hit _ ok hard => (preserves u fit h done fixed0 g ok).mpr hard a b hit,
    fun all => all _ (g.actual.restriction k) (owns u fit h done g k)⟩

#assert_proof_axioms flatSound
#assert_proof_axioms owns
#assert_proof_axioms flatten
#assert_proof_axioms preserves
#assert_proof_axioms least
#print axioms least
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
