import DOverlay

/-! Extend the joined host-facing mapping to the *whole* public C
interface. All staging and copy events, including actual waits, remain
the supplied events. Only the final emitter and observer are redirected
by Live.mapping. The new local edges are explicit model assumptions. -/
namespace Q1.Progress.Output.Dispatch.Overlay
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {d : D}
    {m : ∀ d, Direct.Map v d n g.E g.A}
    {w : ∀ d, EveningC.Gear v d n g.E g.A}
    (o : Observers z) (pre : Before z m)

theorem shared (k : D) (x : Direct.Row v k n) (f : F) :
    (Live.all o m k).addr (Direct.cell x (.output f)) =
      (Stack.output (z.move (schedule pre).inclusion) k).addr (Direct.cell x (.output f)) := by
  have eq := (schedule pre).mapped z k
  have a := congrArg (fun y : Direct.Map v k n g.E g.A => y.addr (Direct.cell x (.output f))) eq
  exact (Live.shares o (m k) x f).trans a.symm

#assert_proof_axioms shared
#print axioms shared
end Q1.Progress.Output.Dispatch.Overlay
