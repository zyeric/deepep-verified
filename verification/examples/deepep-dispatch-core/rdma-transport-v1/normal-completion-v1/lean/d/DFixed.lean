import DProviders
import DCompare
import DTwoHosts

/-! A fixed-clock composition. Code backed by the A/B interfaces can
supply the three control premises and construct the B projection.
A whole-cell interpretation is compared on every accessed item.
For same-graph output address identifications see Compare.sameWriter. -/
namespace Q1.Progress.Output.Dispatch.Stack
open CommVerify.EventGraph CommVerify.DeepEP.Normal
open CreditBridge.Lift
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g}
    {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {maps : ∀ d, Direct.Map v d n E A}

theorem endpoints (history : ∀ k, Q1.Progress.Evening.Provider v k) :
    Endpoints v :=
  fun c d i => (history (i+1)).histories c d i (Nat.lt_succ_self _)

structure Joined (z : DeviceView v n u g) (host : Observers z) (tr : Streams v)
    (P : Program E A Nat) (X : Execution E Nat) (maps : ∀ d, Direct.Map v d n E A) : Prop where
  reads : Q1.Progress.Evening.Provider v n
  result : z.Conclusion host tr
  cells : ∀ d, Direct.Binding v n (u.bytes d) P X (maps d)
  correspondence : ∀ d, ∀ x : Direct.Row v d n,
    ∃ j t, z.Row host x j t ∧ Compare.Agreement (z.port d) X (maps d) x j t ∧
      ∀ f, g.x.readValue (DHost.sample (host.host d) x f) =
        X.readValue ((maps d).read x (.output f))

theorem fixed (cut : Cut v n) (a : Q1.Progress.Evening.Provider v n) (tr : Streams v)
    (host : Observers z) (cells : ∀ d, Direct.Binding v n (u.bytes d) P X (maps d)) :
    Joined z host tr P X maps := by
  have result := DeviceView.endToEnd cut tr host
  refine ⟨a,result,cells,?_⟩
  intro d x
  obtain ⟨j,t,found⟩ := result.rows d x
  exact ⟨j,t,found,Compare.compare (cells d) found.result,
    Compare.sameHost cut.cold cut.done.complete (host.ordered d) (cells d) x⟩

#assert_proof_axioms endpoints
#assert_proof_axioms fixed
#print axioms fixed
end Q1.Progress.Output.Dispatch.Stack
