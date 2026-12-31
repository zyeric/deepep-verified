import DPath
namespace Q1.Progress.Output.Dispatch.Ordered
open CommVerify.DeepEP.Normal
variable {B : Launch} {v : Pair.Trace B} {n : Nat}
def Private (g : Graph) (fill pull : CellsAt v n g) :=
  ∀ d, ∀ x : Direct.Row v d n, ∀ w, g.x.cause (fill d x (.x w)) (pull d x (.x w))

end Q1.Progress.Output.Dispatch.Ordered
