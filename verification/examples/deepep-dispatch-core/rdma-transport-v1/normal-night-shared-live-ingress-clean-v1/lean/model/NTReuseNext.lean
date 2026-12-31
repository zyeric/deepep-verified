import NTReuseWhen

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
open ByteTighten (compatible clipped)
set_option maxRecDepth 65536
set_option maxHeartbeats 200000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "z" => W2.Rise.model u fit h done
local notation "event0" => IngressLabel.event u fit h done
local notation "ch0" => channels u h done fit
local notation "E0" => Carrier z p ⊕ Pulse.Node
local notation "sl" => WireBridge.slice z p
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

/-- The adjacent pairs demanded by any of the original cuts supply the
    exact compatibility test for a single consistent Past-preserving
    witness with Neighbors on every cut. -/
theorem calendarNeighbors {H : Checks p → (z).source.g.E} {Y : Execution (Carrier z p) Nat}
    (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) :
    (∃ Z : Execution E0 Nat, Consistent (WireBridge.code z p H) Z ∧
      ∀ t, _root_.W2.Mask.Past Z (sl t) ∧
        Consistent (maskP (WireBridge.code z p H) (sl t)) (maskX Z (sl t)) ∧
        Neighbors u fit h done p H t (Fuse.dataPart (maskX Z (sl t)))) ↔
    ∀ t a w, ByteTighten.Adjacent (maskP (WireBridge.base z p H) (Live z p t))
        (dormant u fit h done p) (serial u fit h done p) a w →
      ∀ k, Live z p k w → Live z p k a := by
  constructor
  · rintro ⟨Z,_,all⟩ t a w near k live
    have hit := ((all t).2.2).2 a w near
    exact (all k).1 (.inl a) (.inl w) hit.2.2 live
  intro compatibleAdjacent
  obtain ⟨Z,ok,_,_,_,_,rule,_,cuts⟩ := scheduled u fit h done fixed0 g
  refine ⟨Z,ok,fun t => ?_⟩
  obtain ⟨past,valid,_,enforces,_⟩ := cuts t
  refine ⟨past,valid,enforces,?_⟩
  intro a w near
  have dat := ByteTighten.masked (actual u fit h done fixed0 g) (g.actual.restriction t)
  obtain ⟨la,lw,edge⟩ := mixedLocal u fit h done (H:=H) (Y:=Y) t a w (near.localEdge dat)
  exact ⟨la,lw,(rule (.inl a) (.inl w)).mpr ⟨edge,compatibleAdjacent t a w near⟩⟩

#assert_proof_axioms calendarNeighbors

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
