import DFinite
import DOriginal
import DFixed

/-! End-to-end application at a supplied cut. The only A premise is at
that cut. The two plans, four channels and original Joints are fixed
before the proofs. No assumption of further fair offers or safety. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3100000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {E A : Type} {P : Program E A Nat}
    {X : Execution E Nat} {m : ∀ d, Direct.Map v d n E A}

structure Final (z : DeviceView v n u g) (o : Observers z) (P : Program E A Nat)
    (X : Execution E Nat) (m : ∀ d, Direct.Map v d n E A) : Prop where
  fair : v.Fair
  history : ∀ k, Viability.PairTest .history v (fun _ _ => true) k
  together : ∃ tr : Streams v, Stack.Joined z o tr P X m

theorem recorded (finish : v.Finished n) (reads : Q1.Progress.Evening.Provider v n)
    (o : Observers z) (cells : ∀ d, Direct.Binding v n (u.bytes d) P X (m d)) :
    Final z o P X m := by
  obtain ⟨cut,hist,tr,_⟩ := retained reads finish
  exact ⟨terminalFair finish.complete,hist,tr,Stack.fixed cut reads tr o cells⟩

namespace Original
variable (b : Consumer.Both v n u) (run : Programs b) (rings : Consumer.Rings b)
  (usual : Standard b run) (clock : Calls b run) (cut : Cut v n)

noncomputable abbrev withReaders := DeviceView.both cut (projected b run rings usual clock)
noncomputable abbrev readers := DeviceView.observers cut (projected b run rings usual clock)

theorem exactRun (d c : D) :
    HEq (((withReaders b run rings usual clock cut).runs d).run c) ((run d).run c) := by
  have eq := DeviceView.unchanged cut (projected b run rings usual clock) d
  exact (heq_of_eq (congrArg (fun e => e.run c) eq)).trans (identical b run rings usual clock d c)

theorem applyTo (reads : Q1.Progress.Evening.Provider v n)
    (cells : ∀ d, Direct.Binding v n (u.bytes d) P X (m d)) :
    let out := withReaders b run rings usual clock cut
    Final out (readers b run rings usual clock cut) P X m ∧
    ∀ d c, HEq ((out.runs d).run c) ((run d).run c) :=
  ⟨recorded cut.done reads (readers b run rings usual clock cut) cells,
    exactRun b run rings usual clock cut⟩

#assert_proof_axioms recorded
#assert_proof_axioms exactRun
#assert_proof_axioms applyTo
#print axioms recorded
#print axioms applyTo
end Original
end Q1.Progress.Output.Dispatch
