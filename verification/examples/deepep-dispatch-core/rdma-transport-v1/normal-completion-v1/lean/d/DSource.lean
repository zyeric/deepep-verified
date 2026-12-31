import ECProvider
import DAnswers
import DInPlace

/-! A source graph, its maps and the actual private cells. Neither a
correct output value nor the read-from event of the host is requested. -/
namespace Q1.Progress.Output.Dispatch.Entrance
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

structure Source {B : Launch} (v : Pair.Trace B) (n : Nat) (u : DLayout.SharedInput B) where
  g : Graph
  m : ∀ d, Direct.Map v d n g.E g.A
  w : ∀ d, EveningC.Gear v d n g.E g.A
  provider : ∀ d, EveningC.Provider v n (u.bytes d) g.p g.x (m d) (w d)

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (a : Source v n u)

namespace Source
def write : CellsAt v n a.g := fun d x f => (a.w d).fill x f
def read : CellsAt v n a.g := fun d x f => (a.w d).pull x f

theorem bindings : ∀ d, Direct.Binding v n (u.bytes d) a.g.p a.g.x (a.m d) :=
  fun d => (a.provider d).binding

theorem stored : ∀ d, ∀ x : Direct.Row v d n, ∀ f,
    a.g.x.readsFrom (a.read d x f) = a.write d x f ∧
    a.g.x.readValue (a.read d x f) = (u.bytes d).wire x f :=
  fun d x f => (a.provider d).capture x f

#assert_proof_axioms bindings
#assert_proof_axioms stored
#print axioms bindings
#print axioms stored
end Source
end Q1.Progress.Output.Dispatch.Entrance
