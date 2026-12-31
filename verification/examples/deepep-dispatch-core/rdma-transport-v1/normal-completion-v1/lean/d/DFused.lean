import DAddress
import DBinding
import DPath
import DJoined

/-! A host-facing interpretation in addition to the original two
projections. It keeps the provider's first three stages and uses the
device's actual emit for both its own fetch and a different host
sample. Proving both bindings does not identify the old cell-only
emitter with the device emitter. -/
namespace Q1.Progress.Output.Dispatch.Live
open CommVerify.DeepEP.Normal CommVerify.EventGraph
open Stack (output)
set_option maxRecDepth 32768
set_option maxHeartbeats 3300000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {o : Observers z}
    {m : ∀ d, Direct.Map v d n g.E g.A} {fill pull : CellsAt v n g}

abbrev all (o : Observers z) (m : ∀ d, Direct.Map v d n g.E g.A) (d : D) :=
  mapping o (m d)

structure Fused (z : DeviceView v n u g) (o : Observers z)
    (m : ∀ d, Direct.Map v d n g.E g.A) (fill pull : CellsAt v n g) : Prop where
  provider : EndToEnd z o m fill pull
  shared : EndToEnd z o (all o m) fill pull
  simultaneous : ∃ tr : Streams v, Stack.Joined z o tr g.p g.x m ∧
    Stack.Joined z o tr g.p g.x (all o m)
  live : Stack.Shares z (all o m)
  host : ∀ d, ∀ x : Direct.Row v d n, ∀ f,
    DHost.sample (o.host d) x f ≠ (output z d).read x (.output f) ∧
    g.x.readsFrom (DHost.sample (o.host d) x f) = (output z d).writer x (.output f) ∧
    g.x.readsFrom (DHost.sample (o.host d) x f) = g.x.readsFrom ((output z d).read x (.output f)) ∧
    g.x.readValue (DHost.sample (o.host d) x f) = g.x.readValue ((m d).read x (.output f))

theorem fused (endp : Final z o g.p g.x m) (sep : ∀ d, Unique z d)
    (apart : ∀ d, Apart z d (m d))
    (capture : ∀ d, ∀ x : Direct.Row v d n, ∀ f,
      g.x.readsFrom (pull d x f) = fill d x f ∧
      g.x.readValue (pull d x f) = (u.bytes d).wire x f) :
    Fused z o m fill pull := by
  obtain ⟨tr,c⟩ := endp.together
  have also : Stack.Joined z o tr g.p g.x (all o m) :=
    Stack.fixed c.result.cut c.reads tr o
      (fun d => binding o (c.cells d) c.result.cut (sep d) (apart d))
  have other : Final z o g.p g.x (all o m) := ⟨endp.fair,endp.history,tr,also⟩
  have share : Stack.Shares z (all o m) := fun d => shares o (m d)
  refine ⟨endp.observed fill pull capture,other.observed fill pull capture,
    ⟨tr,c,also⟩,share,?_⟩
  intro d x f
  obtain ⟨_,_,row,_,atHost⟩ := c.correspondence d x
  exact ⟨o.distinct d x f,(row.read f).source,(also.identical share x f).2,atHost f⟩

#assert_proof_axioms fused
#print axioms fused

variable (b : Consumer.Both v n u) (run : Original.Programs b) (rings : Consumer.Rings b)
    (usual : Original.Standard b run) (clk : Original.Calls b run)
    (cut : Cut v n) (a : Graph)

theorem computed (d : D) :
    Unique (Original.together b run rings usual clk cut a) d :=
  unique _ d cut (tagged _ d a (extend _ d cut
    (separated d rings (Original.normalized b run usual) (Original.anchored b run clk))))

#assert_proof_axioms computed
#print axioms computed
end Q1.Progress.Output.Dispatch.Live
