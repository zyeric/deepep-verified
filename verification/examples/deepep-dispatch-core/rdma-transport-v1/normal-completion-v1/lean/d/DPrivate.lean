import DSource
import DOrdering
import ECExport

/-! Demand the full C passage for the line already selected by the
device. A private destination edge is a separate fact, obtained from a
matched C link. Value agreement alone gives no causal order. -/
namespace Q1.Progress.Output.Dispatch.Entrance.Source
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (a : Source v n u)

theorem ordered : Ordered.Private a.g a.write a.read :=
  fun d x w => ((a.provider d).flight.supply x (.x w)).cause a.g.ok

def Traceable :=
  ∀ d, ∀ x : Direct.Row v d n, ∀ t, Line v d x.r n x.item t →
    (∀ j, EveningC.At x j → t = j) ∧
    (∀ operand, EveningC.Passage (u.bytes d) a.g.p a.g.x (a.m d) (a.w d) x operand) ∧
    (∀ w, EveningC.Hidden (u.bytes d) a.g.p a.g.x (a.m d) (a.w d) x w) ∧
    (∀ f, EveningC.Read a.g.p a.g.x ((a.m d).read x (.output f))
      ((a.m d).writer x (.output f)) ((u.bytes d).value x f))

theorem traced : a.Traceable := fun d _ _ l => (a.provider d).atLine l

#assert_proof_axioms ordered
#assert_proof_axioms traced
#print axioms traced
end Q1.Progress.Output.Dispatch.Entrance.Source
