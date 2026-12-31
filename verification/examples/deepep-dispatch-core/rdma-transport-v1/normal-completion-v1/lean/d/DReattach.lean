import DReceiver

/-! The types of ingress executions depend on their own event universes.
The receipt records those as HEq. Equality of the whole Safe.Execution
is homogeneous and retains the plan's packing indices. -/
namespace Q1.Progress.Output.Dispatch.Reattach
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2650000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {b : Consumer.Both v n u} {g : Graph} {d : D}
    {a : Direct.Bytes B d}

theorem ext {p : Safe.Plan} (i l : Safe.Execution p) (same : ∀ k, i.run k = l.run k) : i = l := by
  cases i
  cases l
  exact congrArg Safe.Execution.mk (funext same)

theorem attached (p : Provided v n a) (run : Safe.Execution p.plan)
    (clk : ∀ c, (run.run c).flow.c = p.clock c) :
    ∃ (send : ∀ k, p.Tx k) (receive : ∀ k r, p.Rx k r),
      p.attach send receive = run ∧
      ∀ c, (run.run c).flow.c = p.clock c ∧
        (∀ r, (run.run c).e r = (receive c r).e ∧ (run.run c).v r = (receive c r).v) ∧
        (∀ s, HEq ((run.run c).flow.graph s).x ((send c).graph s).x) := by
  let send : ∀ k, p.Tx k := fun c => timed (run.run c) (clk c)
  let receive : ∀ k r, p.Rx k r := fun c => rx (run.run c)
  have eq : p.attach send receive = run :=
    ext _ _ (fun k => leftInverse (run.run k) (clk k) (p.timed k))
  refine ⟨send,receive,eq,?_⟩
  intro k
  rw [← eq]
  have keep := p.same send receive k
  exact ⟨keep.1,keep.2.1,fun s => heq_of_eq (keep.2.2 s)⟩

variable (z : InPlace b g) (rings : Consumer.Rings b)

include rings in
theorem retained (d : D) :
    ∃ (send : ∀ k, (b d).Tx k) (receive : ∀ k r, (b d).Rx k r),
      (b d).attach send receive = z.run d ∧
      ∀ c, ((z.run d).run c).flow.c = (b d).clock c ∧
        (∀ r, ((z.run d).run c).e r = (receive c r).e ∧
          ((z.run d).run c).v r = (receive c r).v) ∧
        (∀ s, HEq (((z.run d).run c).flow.graph s).x ((send c).graph s).x) :=
  attached (b d) (z.run d) (fun k => (z.exactRun rings d k).2.1)

#assert_proof_axioms ext
#assert_proof_axioms attached
#assert_proof_axioms retained
#print axioms retained
end Q1.Progress.Output.Dispatch.Reattach
