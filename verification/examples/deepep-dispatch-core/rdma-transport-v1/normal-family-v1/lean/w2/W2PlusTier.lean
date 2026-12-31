import W2PlusLevel
import W2POFrame
namespace Q1.Progress.Output.Dispatch.W2.Full
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO W2PO.Sparse
set_option maxRecDepth 49152
set_option maxHeartbeats 3700000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (fit : ∀ d, Output.Evening.Fits B d) (h : Q1.Progress.Evening.Provider v n)
    (done : v.Finished n) (a : Source v n u)
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => atCut h.cold done
local notation "g0" => shell b0 (run b0) size0 (standard b0) (calls b0) end0
local notation "base0" => front b0 (run b0) size0 (standard b0) (calls b0) end0
local notation "z0" => InPlace.view base0 size0
local notation "q0" => product fit h done a

noncomputable def rawOrder : Order (Collate.graph g0 a.g) :=
  let init := initial b0 (run b0) size0 (standard b0) (calls b0)
  let level := ceilings (Original.normalized b0 (run b0) (standard b0))
  let first := extend level (DeviceView.inventory end0 init 0)
  let last := extend first (DeviceView.inventory end0 (DeviceView.add end0 init 0) 1)
  combineOrder a.g last

theorem ranks : ∀ i j, (bridge z0 a).edge i j →
    (rawOrder fit h done a).level i ≤ (rawOrder fit h done a).level j := by
  rintro _ _ ⟨d,x,t,f,used,rfl,rfl⟩
  rw [← writerEq fit h done a d x f]
  let z := (q0).placed.view size0
  have walk := DLayout.aligned (u.bytes d) (z.controls d).layout h.cold
    done.complete (z.controls d).votes
  obtain ⟨⟨c,j⟩,_,loc⟩ := Capture.locate walk x
  have dest := ((z.port d).capture.locations (x := x) loc f).2.1
  have e := ((q0).checked.1.same d x f).1.trans dest
  rw [e]
  exact (by decide : 1 ≤ 2)

noncomputable def rank : Order (q0).source.g :=
  let r0 := bridge z0 a
  let schedule := Overlay.schedule (g := r0.graph)
    (z := (z0).move (Device.embed (top g0) r0)) (m := Collate.maps g0 a.g a.m)
    (Device.need (top g0) r0 (z := z0) (m := a.m) (cover z0 a))
  unchanged schedule (through r0 (rawOrder fit h done a) (ranks fit h done a))

noncomputable def framed : Trim (rank fit h done a) where
  edge := Frame.pair z0 a
  bounded := by
    rintro _ _ ⟨d,x,e,_,b,f,k,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · exact .inr (by decide : 0 < 1)
    exact .inr (by decide : 1 < 2)

#assert_proof_axioms rawOrder
#assert_proof_axioms ranks
#assert_proof_axioms rank
#assert_proof_axioms framed
end Q1.Progress.Output.Dispatch.W2.Full
