import DProject
import DSource

/-! Given a single graph and explicit event projections, the conclusion
is forced for that graph. Inputs include complete writer coverage, clock
alignment, handoff order, host synchronization and shared output addresses.
No reference generator is used in this theorem. -/
namespace Q1.Progress.Output.Dispatch.Entrance
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (ready : Q1.Progress.Evening.Provider v n)
    (finish : v.Finished n)
    (fit : ∀ d, Output.Evening.Fits B d)
    (a : Source v n u)
    (z : InPlace (channels u ready finish fit) a.g)
    (o : Observers (z.view (rings u ready finish fit)))

theorem given (same : Stack.Shares (z.view (rings u ready finish fit)) a.m) :
    z.Result (rings u ready finish fit) o a.m a.write a.read ∧
      Lookup.Answers (z.view (rings u ready finish fit)) o a.m a.write a.read := by
  have h := z.evaluate (rings u ready finish fit) o a.m a.write a.read
    finish ready a.bindings a.stored same
  exact ⟨h,Lookup.answers h.through⟩

#assert_proof_axioms given
#print axioms given
end Q1.Progress.Output.Dispatch.Entrance
