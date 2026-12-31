import EVByteContract
import EVByteDrop
import EVByteAdjacent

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

local notation "quiet0" => dormant u fit h done p
local notation "serial0" => serial u fit h done p

open ByteTighten (Local Adjacent Cover eraseCovers)

/-- The input check retains only next-generation transitions and
    same-ticket writer-to-reader pairs. It uses no comparison RF. -/
def Neighbors (p : Posting v) (H : Checks p → (model0).source.g.E) (k : Nat)
    (Z : Execution (Carrier model0 p) Nat) :=
  Enforces u fit h done p H k Z ∧
    ∀ i j, Adjacent (cutP (added model0 p (Join.guarded u h.cold p n) H) ((Live model0 p) k)) (dormant u fit h done p) (serial u fit h done p) i j → Z.cause i j

theorem sparseIff {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) Z) :
    Rules u fit h done p H k Z ↔ Neighbors u fit h done p H k Z :=
  and_congr_right (fun _ => ByteTighten.onlyAdjacent (R := Z.cause)
    (ByteTighten.masked (actual u fit h done fixed0 g) (g.actual.restriction k))
    (fun _ _ _ => ok.causeTrans))

theorem sufficient {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) Z) :
    ((∀ a b, ((cutY (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (live0 k))).cause a b → Z.cause a b) ↔ Neighbors u fit h done p H k Z) ∧
    (Neighbors u fit h done p H k Z →
      Z.coherence = ((cutY Y (live0 k))).coherence ∧
      ∀ r, ((cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k))).access r = .read →
        Z.readsFrom r = Y.readsFrom r ∧ Z.readValue r = Y.readValue r) :=
  ⟨(covers u fit h done fixed0 g ok).trans (sparseIff u fit h done fixed0 g ok),
    fun h0 => recovery u fit h done fixed0 g ok ((sparseIff u fit h done fixed0 g ok).mpr h0)⟩

theorem exactly {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (k : Nat) (i j : actor0) :
    Cover (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) quiet0 serial0 i j ↔ Adjacent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) quiet0 serial0 i j := by
  have dat := ByteTighten.masked (actual u fit h done fixed0 g) (g.actual.restriction k)
  exact ⟨fun e => ByteTighten.adjacentOfDirect dat e.1 e.2,fun e => ⟨e.localEdge dat,e.direct dat⟩⟩

/-- One consistent comparison execution for each simultaneous subset.
    This proves independence for recovery of *causes*, not for values. -/
theorem independent {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (k : Nat) (drop : actor0 → actor0 → Prop) :
    ∃ Z : Execution actor0 Nat, Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) Z ∧ Enforces u fit h done p H k Z ∧
      Z.coherence = ((cutY Y (live0 k))).coherence ∧ Z.readsFrom = Y.readsFrom ∧ Z.readValue = Y.readValue ∧
      (∀ i j, Z.cause i j ↔ ((cutY (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (live0 k))).cause i j ∧ ¬(Adjacent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) quiet0 serial0 i j ∧ drop i j)) ∧
      (∀ i j, Adjacent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) quiet0 serial0 i j → (Z.cause i j ↔ ¬drop i j)) := by
  have dat := ByteTighten.masked (actual u fit h done fixed0 g) (g.actual.restriction k)
  obtain ⟨ok,rf,values,co,prev,all,near⟩ := ByteTighten.eraseFacts dat drop
  refine ⟨eraseCovers (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) (cutY Y (live0 k)) quiet0 serial0 drop,ok,
    (Definite.preserves u fit h done fixed0 g ok).mp prev,co,rf,values,?_,?_⟩
  · intro i j
    rw [all i j,exactly u fit h done fixed0 g k i j,ByteTighten.cutCause (g.past k)]
  exact fun i j hit => near i j ((exactly u fit h done fixed0 g k i j).mpr hit)

#assert_proof_axioms sparseIff
#assert_proof_axioms sufficient
#assert_proof_axioms exactly
#assert_proof_axioms independent
#print axioms independent
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
