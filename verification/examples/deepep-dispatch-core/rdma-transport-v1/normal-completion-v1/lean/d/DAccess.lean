import DTail
import DFixed

/-! The comparison and the exact receive-tail read are simultaneously
witnessed at one queue coordinate and the original eleven timestamps. -/
namespace Q1.Progress.Output.Dispatch.Stack.Joined
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2100000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {o : Observers z} {tr : Streams v}
    {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {m : ∀ d, Direct.Map v d n E A} {d : D}

theorem atRow (h : Joined z o tr P X m) (x : Direct.Row v d n) :
    ∃ j w t, z.Row o x j w ∧ Compare.Agreement (z.port d) X (m d) x j w ∧
      (∀ f, g.x.readValue (DHost.sample (o.host d) x f) = X.readValue ((m d).read x (.output f))) ∧
      Release v n d x.r x.item w ((z.plan d).q j.1 x.r |>.stop j.2.val) t ∧
      ∀ k, Release v n d x.r x.item w ((z.plan d).q j.1 x.r |>.stop j.2.val) k → k = t := by
  obtain ⟨j,w,row,agree,obs⟩ := h.correspondence d x
  obtain ⟨t,rel,uniq⟩ := release h.reads h.result.cut.done.complete row.result.controls
  refine ⟨j,w,t,row,agree,obs,?_⟩
  have coord := row.result.positions.matched
  change Release v n d x.r x.item w (((z.ch d) j.1).queue x.r |>.stop j.2.val) t ∧
    ∀ k, Release v n d x.r x.item w (((z.ch d) j.1).queue x.r |>.stop j.2.val) k → k = t
  rw [← coord.2.1,← coord.1]
  exact ⟨rel,uniq⟩

#assert_proof_axioms atRow
#print axioms atRow
end Q1.Progress.Output.Dispatch.Stack.Joined
