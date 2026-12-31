import DOrdered
import DCellPath
import DOverlay

/-! Index the explicit local output dependencies in the existing order.
This does not impose any ordering between the old B receiver events. -/
namespace Q1.Progress.Output.Dispatch.Ordered
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3300000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u) (run : Original.Programs b) (rings : Consumer.Rings b)
    (usual : Original.Standard b run) (clk : Original.Calls b run) (cut : Cut v n)
    (a : Entrance.Source v n u)

theorem before :
    let g := shell b run rings usual clk cut
    Overlay.Before (view b run rings usual clk cut a.g) (Collate.maps g a.g a.m) := by
  dsimp only
  intro d x t f _
  let z := view b run rings usual clk cut a.g
  let h := gap b run rings usual clk cut
  let g := shell b run rings usual clk cut
  have walk := DLayout.aligned (u.bytes d) (z.controls d).layout cut.cold
    cut.done.complete (z.controls d).votes
  obtain ⟨j,_,eq⟩ := Capture.locate walk x
  have chosen := ((z.port d).capture.locations (x := x) eq f).2.1
  change (h.woven a.g).x.cause (Collate.cells g a.g ((a.m d).read x t))
    (((z.port d).capture.map v n d).writer x (.output f))
  rw [chosen]
  exact .inr (show 1 < 2 from by decide)

theorem original :
    let g := shell b run rings usual clk cut
    let y := graph b run rings usual clk cut a.g
    ∀ d, EveningC.Provider v n (u.bytes d) y.p y.x (Collate.maps g a.g a.m d)
      (Boundary.gear a.g (a.w d) g) :=
  fun d => (gap b run rings usual clk cut).provider a.g (a.provider d)

#assert_proof_axioms before
#assert_proof_axioms original
#print axioms before
#print axioms original
end Q1.Progress.Output.Dispatch.Ordered
