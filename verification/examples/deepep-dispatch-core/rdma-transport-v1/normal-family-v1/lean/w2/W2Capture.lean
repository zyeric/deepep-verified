import W2Rows
import W2CutPlan

/-! Reuse the byte plane and the device capture, not an independently
generated abstract Joint. The only cast is along equality of whole plans. -/
namespace Q1.Progress.Output.Dispatch.W2
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {d : D}
  {g : Graph} {p q : Safe.Plan} (x : Cut v n) (y : Cut v k)

def move (z : Capture g p) (eq : p = q) : Capture g q := eq ▸ z

theorem clocks (z : Capture g p) (eq : p = q) (c : D) :
    HEq (((move z eq).network c).clock) ((z.network c).clock) := by
  cases eq
  rfl

def visible (z : Capture g p) : Prop :=
  ∀ {r} (j : p.Event r) b f, g.x.cause (z.ingress j b) (z.ev j.1 r (.put j.2 f))

theorem moveVisible (z : Capture g p) (eq : p = q) (h : visible z) : visible (move z eq) := by
  cases eq
  exact h

include x y in
theorem lookup (p : Safe.Plan) (d : D) (r : R) (i : Nat) :
    DLayout.byRow v k d r p i = DLayout.byRow v n d r p i := by
  unfold DLayout.byRow
  rw [(CompletedCuts.tables y x d r).2.1]

theorem moveMap (z : Capture g p) (eq : p = q) (d : D) :
    (move z eq).map v k d = mapped x y (z.map v n d) := by
  cases eq
  change z.map v k d = mapped x y (z.map v n d)
  unfold mapped Capture.map
  simp only
  congr 1
  · funext c
    cases c <;> simp only [Capture.address,lookup x y]
  · funext c i
    cases c <;> simp only [Capture.writer,lookup x y]
  · funext a t
    cases t <;> simp only [Capture.reader,old,lookup x y]
    cases h : DLayout.byRow v n d a.r p (a.item.row B d a.r) <;> rfl

open Entrance
variable {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    (z : InPlace (channels u h done fit) g)
    (a : Q1.Progress.Evening.Provider v k) (stop : v.Finished k)

noncomputable def place : InPlace (channels u a stop fit) g where
  received i := move (z.received i) (W2Cut.planEq u fit h done a stop i)
  anchored i c := eq_of_heq ((clocks (z.received i) (W2Cut.planEq u fit h done a stop i) c).trans
    ((heq_of_eq (z.anchored i c)).trans (W2Cut.clockEq u fit h done a stop i c)))
  visible i := moveVisible (z.received i) (W2Cut.planEq u fit h done a stop i) (z.visible i)

#assert_proof_axioms clocks
#assert_proof_axioms moveVisible
#assert_proof_axioms lookup
#assert_proof_axioms moveMap
#assert_proof_axioms place
end Q1.Progress.Output.Dispatch.W2
