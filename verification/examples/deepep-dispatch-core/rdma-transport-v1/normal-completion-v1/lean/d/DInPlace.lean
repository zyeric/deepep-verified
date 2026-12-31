import DPath
import DShared

/-! Direct application to a graph supplied before the proof. B provides
the channels and clock. The caller places their real byte and receiver
events in g, including all conflicting writes. No Joint, Safe.Execution,
safety certificate, or successful host read is a premise. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2850000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {b : Consumer.Both v n u}

structure InPlace (b : Consumer.Both v n u) (g : Graph) where
  received : ∀ d, Capture g (Consumer.plan b d)
  anchored : ∀ d c, ((received d).network c).clock = (b d).clock c
  visible : ∀ d, ∀ {r} (j : (Consumer.plan b d).Event r) byte f,
    g.x.cause ((received d).ingress j byte) ((received d).ev j.1 r (.put j.2 f))

namespace InPlace
variable (z : InPlace b g) (rings : Consumer.Rings b)

def view : DeviceView v n u g where
  ch d := (b d).plan.chan
  controls d := Provided.ledger (b d) (rings d)
  port d := ⟨z.received d,Consumer.byClock b d (z.received d) (z.anchored d) (z.visible d)⟩

noncomputable def run : Original.Programs b := fun d =>
  ⟨fun c => Original.changePack (Original.packing b d c).symm ((z.received d).joint c)⟩

theorem exactRun (d c : D) : HEq ((z.run d).run c) (((z.view rings).runs d).run c) ∧
    ((z.run d).run c).flow.c = (b d).clock c ∧ ((z.run d).run c).e = ((z.received d).joint c).e := by
  obtain ⟨same,clk,obs⟩ := Original.keep (Original.packing b d c).symm ((z.received d).joint c)
  exact ⟨same,clk.trans (z.anchored d c),obs⟩

variable (o : Observers (z.view rings)) (m : ∀ d, Direct.Map v d n g.E g.A)
    (fill pull : CellsAt v n g)

structure Result : Prop where
  correct : ∀ d, Safe.Correct (z.run d)
  projection : ∀ d c, HEq ((z.run d).run c) (((z.view rings).runs d).run c) ∧
    ((z.run d).run c).flow.c = (b d).clock c ∧ ((z.run d).run c).e = ((z.received d).joint c).e
  through : EndToEnd (z.view rings) o m fill pull
  same : ∀ d, ∀ x : Direct.Row v d n, ∀ f,
    (m d).writer x (.output f) = (Stack.output (z.view rings) d).writer x (.output f) ∧
    DHost.Seen g.x (m d) (o.host d) (u.bytes d) x f ∧
    DHost.Seen g.x (Stack.output (z.view rings) d) (o.host d) (u.bytes d) x f ∧
    g.x.readsFrom (DHost.sample (o.host d) x f) = g.x.readsFrom ((m d).read x (.output f))

theorem evaluate (finish : v.Finished n) (allowed : Q1.Progress.Evening.Provider v n)
    (cells : ∀ d, Direct.Binding v n (u.bytes d) g.p g.x (m d))
    (stage : ∀ d, ∀ x : Direct.Row v d n, ∀ f, g.x.readsFrom (pull d x f) = fill d x f ∧
      g.x.readValue (pull d x f) = (u.bytes d).wire x f)
    (aligned : Stack.Shares (z.view rings) m) : Result z rings o m fill pull := by
  have final := recorded finish allowed o cells
  obtain ⟨_,joined⟩ := final.together
  exact ⟨fun d => Safe.safety _,z.exactRun rings,final.observed fill pull stage,
    fun _ x f => ⟨(joined.identical aligned x f).1,joined.observed aligned x f⟩⟩

#assert_proof_axioms exactRun
#assert_proof_axioms evaluate
#print axioms evaluate
end InPlace
end Q1.Progress.Output.Dispatch
