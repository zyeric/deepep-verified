import DFixed
import DTagDirect

/-! A single consistency witness containing two *unchanged* projections.
Equal ranks add no cross-component causal edges. One side can be a
stronger logical reference. Do not infer aliasing, a hardware handoff
or mixed-size reads from this tagged product. -/
namespace Q1.Progress.Output.Dispatch.Collate
open CommVerify.EventGraph CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2600000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {d : D} {g : Graph} (a : Graph)

def pair (g a : Graph) : Bool → Graph
  | false => g
  | true => a

def tier (_ : Bool) : Nat := 0
abbrev graph (g a : Graph) := Union.graph (pair g a) tier
abbrev embed (g a : Graph) : DHost.Inclusion g (graph g a) :=
  Union.inclusion (pair g a) tier false

abbrev view (z : DeviceView v n u g) := z.move (embed g a)

variable {z : DeviceView v n u g}

theorem map (z : DeviceView v n u g) (d : D) :
    ((view a z).port d).capture.map v n d =
      Union.mapping (pair g a) false ((z.port d).capture.map v n d) :=
  (embed g a).remap (z.port d).capture (fun addr : g.A => (⟨false,addr⟩ : Union.A (pair g a)))
    (fun _ _ _ => rfl) v n d

def kept (o : Observers z) : Observers (view a z) where
  host d := Union.host (pair g a) false (o.host d)
  ordered := by
    intro d
    rw [map]
    exact Union.reader (pair g a) tier false (o.ordered d)
  distinct := by
    intro d x f
    rw [map]
    intro eq
    exact o.distinct d x f (eq_of_heq (Sigma.mk.inj eq).2)

theorem same (z : DeviceView v n u g) (d : D) : (view a z).runs d = z.runs d :=
  z.same (embed g a) d

abbrev maps (g a : Graph) (m : ∀ d, Direct.Map v d n a.E a.A)
    (d : D) : Direct.Map v d n (graph g a).E (graph g a).A :=
  Union.mapping (pair g a) true (m d)

def device (g a : Graph) (e : g.E) : (graph g a).E := ⟨false,e⟩
def cells (g a : Graph) (e : a.E) : (graph g a).E := ⟨true,e⟩

theorem disjoint (p : g.E) (q : a.E) :
    (graph g a).p.address (device g a p) ≠ (graph g a).p.address (cells g a q) := by
  intro e
  exact Bool.false_ne_true (congrArg Sigma.fst e)

theorem keepCell (g : Graph) (r : a.E) :
    (graph g a).x.readsFrom (cells g a r) = cells g a (a.x.readsFrom r) ∧
    (graph g a).x.readValue (cells g a r) = a.x.readValue r := ⟨rfl,rfl⟩

theorem keepDevice (r : g.E) :
    (graph g a).x.readsFrom (device g a r) = device g a (g.x.readsFrom r) ∧
    (graph g a).x.readValue (device g a r) = g.x.readValue r := ⟨rfl,rfl⟩

theorem join (cut : Cut v n) (reads : Q1.Progress.Evening.Provider v n)
    (tr : Streams v) (o : Observers z) (m : ∀ d, Direct.Map v d n a.E a.A)
    (b : ∀ d, Direct.Binding v n (u.bytes d) a.p a.x (m d)) :
    Stack.Joined (view a z) (kept a o) tr (graph g a).p (graph g a).x (maps g a m) ∧
    (∀ d, (view a z).runs d = z.runs d) ∧
    (∀ d r j f, (kept a o).host d r j f = device g a (o.host d r j f)) := by
  refine ⟨Stack.fixed cut reads tr (kept a o) ?_,same a z,fun _ _ _ _ => rfl⟩
  intro d
  exact Union.binding (pair g a) tier true (b d)

#assert_proof_axioms kept
#assert_proof_axioms same
#assert_proof_axioms disjoint
#assert_proof_axioms keepCell
#assert_proof_axioms keepDevice
#assert_proof_axioms join
#print axioms join
end Q1.Progress.Output.Dispatch.Collate
