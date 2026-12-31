import EVFreeSite

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F Q)
open SourceOrder SourceNative

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)

local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "b0" => channels u h done fit
local notation "frame0" => W2.Full.framed fit h done cells0
local notation "E0" => Carrier model0 p ⊕ Pulse.Node
local notation "Live0" => Live model0 p k
local notation "dataP" f:arg => _root_.W2.Mask.program
  (added model0 p (Join.guarded u h.cold p n) f) (Live model0 p k)
local notation "mixedP" f:arg => _root_.W2.Mask.program
  (WireBridge.code model0 p f) (WireBridge.slice model0 p k)

/-- A control/clock provider can check exactly the two live endpoints of a
    successive occupied rank, using the actual selected queue plan. -/
def ClockNeighborsAt (p : Posting v) (k : Nat) (Z : Execution (Carrier model0 p) Nat) :=
  ∀ d c r, ∀ i j : Q.Ev ((Consumer.plan b0 d).q c r),
    Live model0 p k (.inl (putBack u fit h done ⟨.queue d c r,i⟩)) →
    Live model0 p k (.inl (putBack u fit h done ⟨.queue d c r,j⟩)) →
    SourceTick.Next (SourceNative.clockOf u fit h done d c r) i j →
    Z.cause (.inl (putBack u fit h done ⟨.queue d c r,i⟩))
      (.inl (putBack u fit h done ⟨.queue d c r,j⟩))

/-- Frame endpoints are the source-backed RowLink rails in exactEdges. -/
def FrameRailsAt (p : Posting v) (k : Nat) (Z : Execution (Carrier model0 p) Nat) :=
  ∀ a b, Live model0 p k (.inl a) → Live model0 p k (.inl b) →
    (frame0).edge a b → Z.cause (.inl a) (.inl b)

/-- Both directions of each frame rail, with the actual queue ticket and
    each byte/field endpoint exposed to the provider. -/
theorem frame_iff_linked_endpoints {Z : Execution (Carrier model0 p) Nat} :
    FrameRailsAt u fit h done p k Z ↔
      ∀ d, ∀ x : Direct.Row v d n, ∀ j : (Consumer.plan b0 d).Event x.r,
        DLayout.RowLink v n d x.r (Consumer.plan b0 d) x.item j →
        ∀ (byte : Fin 1584) (f g : F),
          let ingress := ((model0).placed.received d).ingress j byte
          let fill := (model0).source.write d x f
          let cell := (model0).source.read d x f
          let put := ((model0).placed.received d).ev j.1 x.r (.put j.2 g)
          (Live0 (.inl ingress) → Live0 (.inl fill) → Z.cause (.inl ingress) (.inl fill)) ∧
          (Live0 (.inl cell) → Live0 (.inl put) → Z.cause (.inl cell) (.inl put)) := by
  let R := fun a b : (model0).source.g.E =>
    Live0 (.inl a) → Live0 (.inl b) → Z.cause (.inl a) (.inl b)
  have eq := W2.Full.exactEdges fit h done cells0 R
  constructor
  · intro all d x j linked byte f g
    exact eq.mp (fun a b rail => fun la lb => all a b la lb rail) d x j linked byte f g
  · intro all a b la lb edge
    exact eq.mpr (fun d x j linked byte f g => all d x j linked byte f g) a b edge la lb

/-- At a consistent cut, PO and singleton synchronization already give
    every excluded pair. The two families here may overlap with those paths. -/
theorem enforces_iff_clock_rails {H : Checks p → (model0).source.g.E}
    {Z : Execution (Carrier model0 p) Nat} (ok : Consistent (dataP H) Z) :
    Enforces u fit h done p H k Z ↔
      ClockNeighborsAt u fit h done p k Z ∧ FrameRailsAt u fit h done p k Z := by
  have covered (all : Enforces u fit h done p H k Z)
      (a b : (model0).source.g.E) (la : Live0 (.inl a)) (lb : Live0 (.inl b))
      (small : SourceNative.Small u fit h done a b) : Z.cause (.inl a) (.inl b) := by
    by_cases known : Chain (Given (dataP H)) (.inl a) (.inl b)
    · exact fromGiven ok known
    exact all a b ⟨la,lb,small,known⟩
  constructor
  · intro all
    constructor
    · intro d c r i j la lb next
      exact covered all _ _ la lb (.inl ⟨d,c,r,i,j,next,rfl,rfl⟩)
    · intro a b la lb rail
      exact covered all a b la lb (.inr rail)
  rintro ⟨clock,rails⟩ a b ⟨la,lb,small,_⟩
  rcases small with ⟨d,c,r,i,j,next,rfl,rfl⟩ | rail
  · exact clock d c r i j la lb next
  exact rails a b la lb rail


#assert_proof_axioms frame_iff_linked_endpoints
#assert_proof_axioms enforces_iff_clock_rails
#print axioms enforces_iff_clock_rails
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
