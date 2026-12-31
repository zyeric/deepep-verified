import EVByteHorizon
import EVByteNumber
import EVByteSilence

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 250000
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open Definite

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "visible0" => Definite.Joined model0 p (Exposed u fit h done)
local notation "live0" => Live model0 p
local notation "actor0" => Carrier model0 p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

open ByteIndex

/-- A number on actual carrier events. The check arm is outside the
    selected address family and contributes no local comparison. -/
noncomputable def serial (q : Posting v) : Carrier model0 q → Nat :=
  Sum.elim (nativeNumber u fit h done) (fun _ => 0)

local notation "quiet0" => dormant u fit h done p
local notation "serial0" => serial u fit h done p

theorem byteOrder {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p H Y)
    (a b : actor0) (left : quiet0 a) (right : quiet0 b)
    (wa : ((added model0 p (Join.guarded u h.cold p n) H)).access a = .write) (wb : ((added model0 p (Join.guarded u h.cold p n) H)).access b = .write)
    (same : ((added model0 p (Join.guarded u h.cold p n) H)).address a = ((added model0 p (Join.guarded u h.cold p n) H)).address b) :
    Y.coherence a b ↔ serial0 a < serial0 b := by
  cases a with
  | inr x => exact False.elim (left True.intro)
  | inl i =>
    cases b with
    | inr y => exact False.elim (right True.intro)
    | inl j =>
      exact (g.actual.physicalCo i j).trans
        (ByteIndex.coherenceIff u fit h done i j left right wa wb same)

theorem numbered {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Join.Recorded model0 p H Y) (r : actor0)
    (outside : quiet0 r) (rd : ((added model0 p (Join.guarded u h.cold p n) H)).access r = .read) :
    serial0 (Y.readsFrom r) = serial0 r := by
  cases r with
  | inr x => exact False.elim (outside True.intro)
  | inl i =>
    rw [(g.actual.physicalData i).1]
    exact ByteIndex.readNumber u fit h done i outside rd

theorem actual {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) :
    ByteTighten.Data (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0 := by
  refine ⟨g.actual.valid,linked u fit h done g,noTail u fit h done fixed0 g,?_,
    numbered u fit h done g⟩
  intro a b right
  constructor
  · intro co
    obtain ⟨wa,wb,same⟩ := g.actual.valid.coherenceTyped co
    have left := (linked u fit h done g a b same).mpr right
    exact ⟨wa,wb,same,(byteOrder u fit h done g a b left right wa wb same).mp co⟩
  rintro ⟨wa,wb,same,lt⟩
  have left := (linked u fit h done g a b same).mpr right
  exact (byteOrder u fit h done g a b left right wa wb same).mpr lt

#assert_proof_axioms byteOrder
#assert_proof_axioms numbered
#assert_proof_axioms actual
#print axioms actual
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
