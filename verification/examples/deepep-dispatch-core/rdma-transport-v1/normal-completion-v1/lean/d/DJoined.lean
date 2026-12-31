import DTerminal
import DProduct
import DAccess
import DShared

/-! A common graph and fixed cut for the exact four channel executions,
both domains and all stages of the supplied cell interpretation. The
tagged construction supports comparing two descriptions, while
Stack.Joined.observed handles actual shared output addresses. -/
namespace Q1.Progress.Output.Dispatch.Original
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
  (b : Consumer.Both v n u) (run : Programs b) (rings : Consumer.Rings b)
  (usual : Standard b run) (clock : Calls b run) (cut : Cut v n) (a : Graph)

noncomputable abbrev together := Collate.view a (withReaders b run rings usual clock cut)
noncomputable abbrev observe := Collate.kept a (readers b run rings usual clock cut)

theorem originalJoint (d c : D) :
    HEq (((together b run rings usual clock cut a).runs d).run c) ((run d).run c) := by
  have same := Collate.same a (withReaders b run rings usual clock cut) d
  exact (heq_of_eq (congrArg (fun z => z.run c) same)).trans
    (exactRun b run rings usual clock cut d c)

theorem assemble (reads : Q1.Progress.Evening.Provider v n)
    (m : ∀ d, Direct.Map v d n a.E a.A)
    (cells : ∀ d, Direct.Binding v n (u.bytes d) a.p a.x (m d)) :
    let g := DeviceView.bothGraph cut (projected b run rings usual clock)
    let full := Collate.graph g a
    let out := together b run rings usual clock cut a
    Final out (observe b run rings usual clock cut a) full.p full.x (Collate.maps g a m) ∧
      (∀ d c, HEq ((out.runs d).run c) ((run d).run c)) ∧
      (∀ r, full.x.readsFrom (Collate.cells g a r) = Collate.cells g a (a.x.readsFrom r) ∧
            full.x.readValue (Collate.cells g a r) = a.x.readValue r) := by
  obtain ⟨_,hist,tr,_⟩ := retained reads cut.done
  have joined := Collate.join a cut reads tr (readers b run rings usual clock cut) m cells
  exact ⟨⟨terminalFair cut.done.complete,hist,tr,joined.1⟩,
    originalJoint b run rings usual clock cut a,Collate.keepCell a _⟩

#assert_proof_axioms originalJoint
#assert_proof_axioms assemble
#print axioms assemble
end Q1.Progress.Output.Dispatch.Original
