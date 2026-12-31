import EBSpec
import EBGraph

/-! Two interfaces. 'attach' preserves a supplied event graph.
'model' deterministically adds the stronger, logical byte plane
and receiver to the measured control schedule. -/
namespace Q1.Progress.Output.Evening
open CommVerify.DeepEP.Normal
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {data : Payload B d}

def Payload.seed (B : Launch) (d : D) : Payload B d where
  src s t := Chain.Channel.Packing.seed s t (B.mask s d t).val
  lo := Fin.val
  experts _ := 1
  pad _ _ _ _ := 0
  legal _ _ _ := Chain.Channel.Packing.seedLegal _ _ _
  mask s t _ := Chain.Channel.Packing.seedMask s t _ (B.mask s d t).isLt

def Payload.ofPlan {p : Safe.Plan} (h : Bridge.InputMatch B d p) : Payload B d where
  src := p.src
  lo := p.lo
  experts := p.experts
  pad := p.pad
  legal s t ht := p.legal s t (by rw [h.lengths];exact ht)
  mask := h.mask

namespace Projection
variable (z : Projection v n d data)
abbrev Tx (c : D) := Fabric (z.plan.chan c) c (z.plan.packed c) (z.clock c)
abbrev Rx (c : D) (r : R) := Fabric.Receive (z.plan.chan c) (z.plan.valid c) (z.plan.packed c) r

def attach (g : ∀ c, z.Tx c) (rx : ∀ c r, z.Rx c r) : Safe.Execution z.plan :=
  ⟨fun c => Fabric.attach (z.plan.valid c) (g c) (z.timed c) (rx c)⟩

theorem same (g : ∀ c, z.Tx c) (rx : ∀ c r, z.Rx c r) (c) :
    let j := (z.attach g rx).run c
    j.flow.c = z.clock c ∧ (∀ r, j.e r = (rx c r).e ∧ j.v r = (rx c r).v) ∧
    (∀ s, (j.flow.graph s).x = ((g c).graph s).x) :=
  Fabric.preserves _ _ _ _

theorem later (c : D) : Model.Later (z.clock c) := by
  intro r s i b hit
  obtain ⟨j,hj⟩ := (((z.plan.valid c).route r).issued s i.val).mp ⟨i.isLt,hit⟩
  obtain ⟨e,k,_,_,line,inspect,serve,_⟩ := z.anchored c r j
  unfold Chain.Channel.stamp at inspect
  change (z.plan.chan c).selectedAt r j = (s,i.val) at hj
  rw [hj] at inspect serve
  exact Nat.le_trans (Nat.le_of_eq inspect)
    (Nat.le_trans (Nat.le_of_lt line.path.order.1) (Nat.le_of_eq (serve b).symm))

noncomputable def model (prior : D → S → Nat → Nat) (init : D → R → Q.Cell → Nat) :
    Safe.Execution z.plan :=
  ⟨fun c => Model.joint (z.plan.valid c) c (z.plan.packed c) (z.clock c) (z.timed c)
    (z.later c) (prior c) (init c)⟩

theorem anchoredModel (prior : D → S → Nat → Nat) (init : D → R → Q.Cell → Nat) (c : D) :
    let j := (z.model prior init).run c
    Anchored v n d z.plan c j.flow.c ∧ ∀ r, (j.v r).initial = init c r :=
  ⟨z.anchored c,fun _ => rfl⟩

#assert_proof_axioms same
#assert_proof_axioms later
#assert_proof_axioms anchoredModel
#print axioms attach
#print axioms model
end Projection
end Q1.Progress.Output.Evening
