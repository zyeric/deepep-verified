import DGiven
import DReattach
import DGrant

/-! Stronger supplied-graph application. B's attach consumes the exact
receivers reconstructed from the actual graph, with the actual RF for
both tail and credit. The proof connects a wrapped row to the unique
grant and the publication identifying the batch on the very same line. -/
namespace Q1.Progress.Output.Dispatch.Entrance
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (ready : Q1.Progress.Evening.Provider v n)
    (finish : v.Finished n) (fit : ∀ d, Output.Evening.Fits B d)
    (a : Source v n u) (z : InPlace (channels u ready finish fit) a.g)
    (o : Observers (z.view (rings u ready finish fit)))

theorem observed (same : Stack.Shares (z.view (rings u ready finish fit)) a.m) :
    let b := channels u ready finish fit
    let size := rings u ready finish fit
    z.Result size o a.m a.write a.read ∧
    Lookup.Answers (z.view size) o a.m a.write a.read ∧
    (∀ d, ∃ (tx : ∀ c, (b d).Tx c) (rx : ∀ c r, (b d).Rx c r),
      (b d).attach tx rx = z.run d ∧ Safe.Correct ((b d).attach tx rx)) ∧
    ∀ d, ∀ x : Direct.Row v d n, ∃ j w k,
      Through (z.view size) o (a.m d) x j w k (a.write d x) (a.read d x) ∧
      (4 ≤ x.item.ticket → ∃ t, Funding.Grant v d n x.item w t ∧
        ∀ i, Funding.Grant v d n x.item w i → i = t) := by
  obtain ⟨actual,queries⟩ := given ready finish fit a z o same
  refine ⟨actual,queries,?_,?_⟩
  · intro d
    obtain ⟨tx,rx,eq,_⟩ := Reattach.retained z (rings u ready finish fit) d
    exact ⟨tx,rx,eq,by rw [eq]; exact actual.correct d⟩
  · intro d x
    obtain ⟨j,w,k,h⟩ := actual.through.each d x
    exact ⟨j,w,k,h,Funding.grant (atCut ready.cold finish) ready h.batch.line⟩

#assert_proof_axioms observed
#print axioms observed
end Q1.Progress.Output.Dispatch.Entrance
