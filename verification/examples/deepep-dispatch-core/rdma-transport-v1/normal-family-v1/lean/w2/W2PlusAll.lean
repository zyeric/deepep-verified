import W2PlusLabels
import W2Transport

/-! Lift the all-rows calendar through both host appends and the thin C
bridge. The endpoint is exactly the supplied sparse graph. No new
execution, source, or visibility relation is picked at a later cut. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse.Window
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask (Family Ends backward bounded)
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (fit : ∀ d, Output.Evening.Fits B d) (h : Q1.Progress.Evening.Provider v n)
    (done : v.Finished n) (a : Source v n u)
local notation "b0" => channels u h done fit
local notation "q0" => product fit h done a

theorem across (x y : Label b0) (lt : x.whenAt < y.whenAt) :
    Split (q0).source.g (x.event (q0).placed) (y.event (q0).placed) := by
  let b := b0
  let size := rings u h done fit
  let cut := atCut h.cold done
  let norm := Original.normalized b (run b) (standard b)
  let init := initial b (run b) size (standard b) (calls b)
  let g := shell b (run b) size (standard b) (calls b) cut
  let z := (front b (run b) size (standard b) (calls b) cut).view size
  let r0 := bridge z a
  let schedule := Overlay.schedule (g := r0.graph)
    (z := z.move (Device.embed (top g) r0)) (m := Collate.maps g a.g a.m)
    (Device.need (top g) r0 (z := z) (m := a.m) (cover z a))
  have sep := split norm (parts b) x y lt
  have full := Split.joined z a schedule (Split.readers init cut sep)
  rcases x with ⟨_,_,_,_,l⟩
  rcases y with ⟨_,_,_,_,k⟩
  cases l <;> cases k <;> exact full

theorem simultaneous :
    Ends (q0).source.g.p (q0).source.g.x (Labels (q0).placed) n := by
  refine (bounded (q0).source.g.ok).mpr ⟨?_,?_⟩
  · rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩ path
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨_,early,later,past,rf⟩ := across fit h done a y x bad
    exact later (backward rf past path early)
  rintro _ _ ⟨z,rfl,rfl⟩
  exact z.small

variable {fit h done} (q : Supplied u fit h done)
local notation "z0" => q.placed.view (rings u h done fit)

/-- Every byte selected on every queue is marked at its actual hit. -/
theorem allHits (d c : D) (r : R) (j : ((Consumer.plan b0 d).q c r).I)
    (byte : Chain.ByteIx) :
    Labels q.placed ((q.placed.received d).ingress (r := r) ⟨c,j⟩ byte)
      (((q.placed.received d).network c).clock.atHit r j byte) := by
  obtain ⟨p,rfl⟩ := anchors b0 d c r j
  refine ⟨⟨d,c,r,p,.hit byte⟩,rfl,?_⟩
  rw [q.placed.anchored]
  exact p.service byte

/-- The same marks cover both the actual C output writer and B.emit. -/
theorem allRows (d : D) (x : Direct.Row v d n) {t : Clocks} (l : EveningC.At x t) (f : F) :
    (q.source.m d).writer x (.output f) = (Stack.output z0 d).writer x (.output f) ∧
    Labels q.placed ((q.source.m d).writer x (.output f)) t.finish := by
  have eq := (q.checked.1.same d x f).1
  refine ⟨eq,?_⟩
  rw [eq]
  let z := z0
  have walk := DLayout.aligned (u.bytes d) (z.controls d).layout h.cold
    done.complete (z.controls d).votes
  obtain ⟨⟨c,j⟩,matchJ,loc⟩ := Capture.locate walk x
  have dest := ((z.port d).capture.locations (x := x) loc f).2.1
  have same : Bridge.Matches B d x.item (b0 d).plan x.r ⟨c,j⟩ := matchJ.matched
  obtain ⟨p,eqJ,eqT⟩ := reference b0 d c x.r j l same
  refine ⟨⟨d,c,x.r,p,.emit f⟩,?_,congrArg Clocks.finish eqT.symm⟩
  change _ = (q.placed.received d).ev c x.r (.emit p.index f)
  rw [eqJ]
  exact dest

#assert_proof_axioms across
#assert_proof_axioms simultaneous
#assert_proof_axioms allHits
#assert_proof_axioms allRows
#print axioms simultaneous
end Q1.Progress.Output.Dispatch.W2PO.Sparse.Window
