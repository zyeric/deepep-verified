import W2POSparseSafe
import W2POSparseResult

/-! Lift the two-event cut to the same supplied graph as the inspected
sparse customer. No constraints on other rows or C events are hidden in
PairMark, which only names an older emit and a later payload hit. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open Chain (Reader ByteIx)
open _root_.W2.Mask (Family)
set_option maxRecDepth 32768
set_option maxHeartbeats 1550000

section General
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (fit : ∀ d, Output.Evening.Fits B d) (h : Q1.Progress.Evening.Provider v n)
    (done : v.Finished n) (a : Source v n u)

theorem lifted (d c : D) (r : Reader)
    (i j : ((Consumer.plan (channels u h done fit) d).q c r).I)
    (b : ByteIx) (f : F) (dist : i.val + 4 ≤ j.val) :
    let q := product fit h done a
    let z := q.placed.view (rings u h done fit)
    Split q.source.g ((z.port d).capture.ev c r (.emit i f))
      ((z.port d).capture.ingress (r := r) ⟨c,j⟩ b) := by
  let plans := channels u h done fit
  let size := rings u h done fit
  let cut := atCut h.cold done
  let norm := Original.normalized plans (run plans) (standard plans)
  let init := initial plans (run plans) size (standard plans) (calls plans)
  let g := shell plans (run plans) size (standard plans) (calls plans) cut
  let z := (front plans (run plans) size (standard plans) (calls plans) cut).view size
  let r0 := bridge z a
  let schedule := Overlay.schedule (g := r0.graph)
    (z := z.move (Device.embed (top g) r0)) (m := Collate.maps g a.g a.m)
    (Device.need (top g) r0 (z := z) (m := a.m) (cover z a))
  have slots : ((Consumer.plan plans d).q c r).capacity = 4 := (size d c).2.2 r
  have gap := splitRun norm (nativeParts plans) d c r i j b f (by rw [slots]; exact dist)
  have full := Split.readers init cut gap
  exact Split.joined z a schedule full

theorem sameQueue (d : D) {r s : Reader}
    (i : (Consumer.plan (channels u h done fit) d).Event r)
    (j : (Consumer.plan (channels u h done fit) d).Event s)
    (b : ByteIx) (f : F) (readers : r = s) (chan : i.1 = j.1)
    (dist : i.2.val + 4 ≤ j.2.val) :
    let q := product fit h done a
    let z := q.placed.view (rings u h done fit)
    Split q.source.g ((z.port d).capture.ev i.1 r (.emit i.2 f))
      ((z.port d).capture.ingress j b) := by
  subst s
  obtain ⟨c,x⟩ := i
  obtain ⟨k,y⟩ := j
  change c = k at chan
  subst k
  exact lifted fit h done a d c r x y b f dist
end General

#assert_proof_axioms lifted
#assert_proof_axioms sameQueue
#print axioms sameQueue
end Q1.Progress.Output.Dispatch.W2PO.Sparse
