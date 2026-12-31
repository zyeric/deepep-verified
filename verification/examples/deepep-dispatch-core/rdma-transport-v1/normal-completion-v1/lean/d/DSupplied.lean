import DActual

/-! Group the inputs of Entrance.observed. They include no host value,
RF choice for returned data, Joint, Safe.Execution or correctness proof. -/
namespace Q1.Progress.Output.Dispatch.Entrance
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2750000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (ready : Q1.Progress.Evening.Provider v n) (finish : v.Finished n)

structure Supplied where
  source : Source v n u
  placed : InPlace (channels u ready finish fit) source.g
  observers : Observers (placed.view (rings u ready finish fit))
  shares : Stack.Shares (placed.view (rings u ready finish fit)) source.m

namespace Supplied
variable {u fit ready finish} (q : Supplied u fit ready finish)

def Checked :=
  let b := channels u ready finish fit
  let r := rings u ready finish fit
  q.placed.Result r q.observers q.source.m q.source.write q.source.read ∧
  Lookup.Answers (q.placed.view r) q.observers q.source.m q.source.write q.source.read ∧
  (∀ d, ∃ (tx : ∀ c, (b d).Tx c) (rx : ∀ c r, (b d).Rx c r),
    (b d).attach tx rx = q.placed.run d ∧ Safe.Correct ((b d).attach tx rx)) ∧
  ∀ d, ∀ x : Direct.Row v d n, ∃ j w k,
    Through (q.placed.view r) q.observers (q.source.m d) x j w k
      (q.source.write d x) (q.source.read d x) ∧
    (4 ≤ x.item.ticket → ∃ t, Funding.Grant v d n x.item w t ∧
      ∀ i, Funding.Grant v d n x.item w i → i = t)

theorem checked : q.Checked :=
  observed ready finish fit q.source q.placed q.observers q.shares

#assert_proof_axioms checked
#print axioms checked
end Supplied
end Q1.Progress.Output.Dispatch.Entrance
