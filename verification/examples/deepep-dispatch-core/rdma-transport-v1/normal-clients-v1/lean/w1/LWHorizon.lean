import LWCarry
import W2Inversion

/-! Reindexing a completed observation does not alter the partial
calendar that timestamps a fill at copy and an emit at finish. Thus no
choice of a later completion can repair an inverted cause in that graph. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal Entrance
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 49152
set_option maxHeartbeats 7000000
variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}
    (q : Supplied u fit h done) (p : Provider v k) (stop : v.Finished k)

local notation "c0" => atCut h.cold done
local notation "c1" => atCut p.cold stop

theorem stamp_eq :
    (W2.Stamp (W2.reindex q p stop).source : q.source.g.E → Nat → Prop) =
      W2.Stamp q.source := by
  funext e t
  apply propext
  constructor
  · intro marked
    cases marked with
    | fill x a f => exact W2.Stamp.fill (W2.old c0 c1 x) (W2.rowAt c0 c1 a) f
    | emit x a f => exact W2.Stamp.emit (W2.old c0 c1 x) (W2.rowAt c0 c1 a) f
  · intro marked
    refine W2.Stamp.rec (s := q.source)
      (motive := fun i j _ => W2.Stamp (W2.reindex q p stop).source i j) ?_ ?_ marked
    · intro d x i a f
      exact W2.Stamp.fill (W2.old c1 c0 x) (W2.rowAt c1 c0 a) f
    · intro d x i a f
      exact W2.Stamp.emit (W2.old c1 c0 x) (W2.rowAt c1 c0 a) f

def Calendar (q : Supplied u fit h done) (p : Provider v k) (stop : v.Finished k) :=
  let z := W2.reindex q p stop
  let P := q.source.g.p
  let X := q.source.g.x
  let first := W2.Stamp q.source
  let later := W2.Stamp z.source
  Preserved q p stop ∧ later = first ∧
  _root_.W2.Mask.Window P X later = _root_.W2.Mask.Window P X first ∧
  (∀ seen, _root_.W2.Mask.Family P X later seen ↔ _root_.W2.Mask.Family P X first seen) ∧
  (W2.FitsTime z.source ↔ W2.FitsTime q.source) ∧
  (W2.FitsTime z.source ↔ _root_.W2.Mask.Ordered P X first)

theorem calendar : Calendar q p stop := by
  have eq := stamp_eq q p stop
  refine ⟨preserved q p stop,eq,?_,?_,?_,?_⟩
  · exact congrArg (_root_.W2.Mask.Window q.source.g.p q.source.g.x) eq
  · intro seen
    rw [eq]
  · unfold W2.FitsTime
    rw [eq]
    exact Iff.rfl
  unfold W2.FitsTime
  rw [eq]
  exact _root_.W2.Mask.criterion q.source.g.ok

#assert_proof_axioms stamp_eq
#assert_proof_axioms calendar
#print axioms calendar
end Q1.Progress.Output.Dispatch.Late
