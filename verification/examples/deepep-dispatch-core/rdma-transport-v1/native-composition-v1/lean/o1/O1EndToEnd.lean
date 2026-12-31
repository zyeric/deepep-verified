import O1Commit
import O1Handoff
import O1InverseMerge

/-! Client of the control and field interfaces. All observations belong
to a single named trace, cutoff, destination, and external graph.
An instruction implementation still owes the mapping and its contracts. -/
namespace Q1.Progress.Output.Direct
open CommVerify.EventGraph
variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Map v d n E A} {a : Bytes B d}

structure Binding (v : Pair.Trace B) (n : Nat) (a : Bytes B d) (P : Program E A Nat)
    (X : Execution E Nat) (m : Map v d n E A) : Prop where
  cold : v.state 0 = Pair.initial B
  ok : Consistent P X
  cells : Memory cold P X m
  edges : Edges P X m
  operations : Operations P X m a

structure Delivered (cold : v.state 0 = Pair.initial B) (a : Bytes B d) (P : Program E A Nat)
    (X : Execution E Nat) (m : Map v d n E A) (x : Row v d n) : Prop where
  path : ∃ i, Line v d x.r n x.item i ∧ ∀ j, Line v d x.r n x.item j → j = i
  values : Observed X m a x
  index : ∀ l, scatter cold X m l x = some (x.item.row B d x.r)
  written : ∀ f, P.address (m.writer x (.output f)) =
    m.addr (.output x.r (x.item.row B d x.r) f)
  inverse : Inverse.pull (fun c => Output.observe v c d x.r n) B d x.r
    (x.item.key B).1 (x.item.key B).2 = some x.item

variable (h : Binding v n a P X m)
include h

theorem Binding.prefix (x : Row v d n) : Delivered h.cold a P X m x := by
  have order := h.edges.ordered h.cold h.ok
  obtain ⟨reads,addresses,stores⟩ := h.cells.delivered h.ok order h.operations x
  obtain ⟨i,li⟩ := line h.cold x.actual
  refine ⟨⟨i,li,fun _ r => r.unique li⟩,reads,addresses,stores,?_⟩
  exact (Inverse.pull_iff h.cold (fun _ => rfl)).mpr ⟨x.actual,rfl⟩

theorem Binding.total (done : Done v n) :
    (∀ r, Result v d r n) ∧
    ∀ r s t, wants B d r s t ↔
      ∃ e, ∃ z : Actual v d r n e, e.key B = (s,t) ∧
        Delivered h.cold a P X m ⟨r,e,z⟩ ∧
        ∀ f, Actual v d r n f → f.key B = (s,t) → f = e := by
  have valid := result h.cold done d
  refine ⟨valid,fun r s t => ?_⟩
  rw [(valid r).delivery]
  constructor
  · rintro ⟨e,z,eq,once⟩
    exact ⟨e,z,eq,h.prefix _,once⟩
  · rintro ⟨e,z,eq,_,once⟩
    exact ⟨e,z,eq,once⟩

theorem Binding.atAddress (done : Done v n) (r k) :
    k < (keys B d r).length ↔
    ∃ e, ∃ z : Actual v d r n e, e.row B d r = k ∧
      Delivered h.cold a P X m ⟨r,e,z⟩ ∧ ∀ f, Actual v d r n f → f.row B d r = k → f = e := by
  rw [(result h.cold done d r).rows]
  constructor
  · rintro ⟨e,z,eq,once⟩
    exact ⟨e,z,eq,h.prefix _,once⟩
  · rintro ⟨e,z,eq,_,once⟩
    exact ⟨e,z,eq,once⟩

variable {C : Launch} {w : Pair.Trace C} {k : Nat}
  {E' A' : Type} {P' : Program E' A' Nat} {Y : Execution E' Nat}
  {b : Bytes C d} {m' : Map w d k E' A'}

theorem Binding.rebatch (g : Binding w k b P' Y m')
    (x : Row v d n) (right : Done w k) (same : Routes B C d x.r)
    (input : ∀ s t, wants B d x.r s t → CommVerify.DeepEP.Normal.Q.spec (a.input x.r) s t =
      CommVerify.DeepEP.Normal.Q.spec (b.input x.r) s t) :
    ∃ f, ∃ z : Actual w d x.r k f,
      x.item.key B = f.key C ∧ x.item.row B d x.r = f.row C d x.r ∧
      (∀ y, Actual w d x.r k y → x.item.row B d x.r = y.row C d x.r → y = f) ∧
      ∀ field, X.readValue (m.read x (.output field)) =
        Y.readValue (m'.read ⟨x.r,f,z⟩ (.output field)) := by
  obtain ⟨f,z,eq,loc,uniq⟩ := same.matching x.actual (result g.cold right d x.r)
  refine ⟨f,z,eq,loc,uniq,fun u => ?_⟩
  rw [(h.prefix x).values.output,(g.prefix ⟨x.r,f,z⟩).values.output]
  have data := input _ _ x.actual.eligible
  change CommVerify.DeepEP.Normal.Q.spec (a.input x.r) (x.item.key B).1 (x.item.key B).2 u =
    CommVerify.DeepEP.Normal.Q.spec (b.input x.r) (f.key C).1 (f.key C).2 u
  rw [data,eq]

#assert_proof_axioms Binding.prefix
#assert_proof_axioms Binding.total
#assert_proof_axioms Binding.atAddress
#assert_proof_axioms Binding.rebatch
#print axioms Binding.total
#print axioms Binding.rebatch
end Q1.Progress.Output.Direct
