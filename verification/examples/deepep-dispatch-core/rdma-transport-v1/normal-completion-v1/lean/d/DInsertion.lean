import DMiddle
import DCarry
import DAddress

/-! Transport only by injective event maps, preserving complete component
observations. The inserted component is in a separate address space.
The cross-component order is explicitly stronger than isolated runs. -/
namespace Q1.Progress.Output.Dispatch.Boundary
open CommVerify.EventGraph CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} (b : Boundary g) (a : Graph) {d : D}

abbrev inserted (z : DeviceView v n u g) := z.move (b.includeDevice a)

variable {z : DeviceView v n u g}
theorem output (z : DeviceView v n u g) (d : D) :
    Stack.output (b.inserted a z) d =
      Union.mapping (Collate.pair g a) false (Stack.output z d) :=
  (b.includeDevice a).remap (z.port d).capture
    (fun addr : g.A => (⟨false,addr⟩ : Union.A (Collate.pair g a))) (fun _ _ _ => rfl) v n d

def observing (o : Observers z) : Observers (b.inserted a z) where
  host d := Union.host (Collate.pair g a) false (o.host d)
  ordered := by
    intro k
    change DHost.Reader _ _ (Stack.output (b.inserted a z) k) _
    rw [output]
    exact (b.order a).reader (Union.reader (Collate.pair g a) Collate.tier false (o.ordered k))
  distinct := by
    intro k x f
    change _ ≠ (Stack.output (b.inserted a z) k).read x (.output f)
    rw [output]
    intro eq
    exact o.distinct k x f (eq_of_heq (Sigma.mk.inj eq).2)

theorem original (z : DeviceView v n u g) (d : D) :
    (b.inserted a z).runs d = z.runs d := z.same (b.includeDevice a) d

theorem unique (h : Live.Unique z d) : Live.Unique (b.inserted a z) d := by
  unfold Live.Unique
  rw [output]
  intro r s k l f t hk hl eq
  exact h r s k l f t hk hl (eq_of_heq (Sigma.mk.inj eq).2)

theorem apart (z : DeviceView v n u g) (m : Direct.Map v d n a.E a.A) :
    Live.Apart (b.inserted a z) d (Union.mapping (Collate.pair g a) true m) := by
  unfold Live.Apart
  rw [output]
  intro r k f s l t _ eq
  exact Bool.false_ne_true (congrArg Sigma.fst eq)

theorem cells {m : Direct.Map v d n a.E a.A} {data : Direct.Bytes B d}
    (h : Direct.Binding v n data a.p a.x m) :
    Direct.Binding v n data (b.woven a).p (b.woven a).x
      (Union.mapping (Collate.pair g a) true m) :=
  (b.order a).binding (Union.binding (Collate.pair g a) Collate.tier true h)

#assert_proof_axioms observing
#assert_proof_axioms original
#assert_proof_axioms unique
#assert_proof_axioms apart
#assert_proof_axioms cells
#print axioms cells
end Q1.Progress.Output.Dispatch.Boundary
