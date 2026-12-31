import DLiveOutput
import DProduct
import DConsume

/-! Check output address injectivity in the actual embedded channel
namespaces. It is not inferred from a comparison of values. -/
namespace Q1.Progress.Output.Dispatch.Live
open CommVerify.DeepEP.Normal CommVerify.EventGraph
open Stack (output)
set_option maxRecDepth 32768
set_option maxHeartbeats 2600000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} (z : DeviceView v n u g) (d : D)

abbrev region (c : D) (r : R) (k : Nat) (f : F) : g.A :=
  ((z.port d).capture.device c r).place.addr (.output k f)

def Partition := ∀ c b r s k l f a,
    region z d c r k f = region z d b s l a → r = s ∧ k = l ∧ f = a

variable (cut : Cut v n)
include cut
theorem inside (r : R) (k : Nat) (f : F) (lt : k < (Output.keys B d r).length) :
    ∃ c, (output z d).addr (.output r k f) = region z d c r k f := by
  obtain ⟨e,actual,pos,_⟩ := ((cut.rows d r).rows k).mp lt
  subst k
  let x : Direct.Row v d n := ⟨r,e,actual⟩
  have walk := DLayout.aligned (u.bytes d) (z.controls d).layout cut.cold
    cut.done.complete (z.controls d).votes
  obtain ⟨j,row,eq⟩ := Capture.locate walk x
  refine ⟨j.1,((z.port d).capture.locations (x := x) eq f).1.trans ?_⟩
  exact congrArg (fun k => region z d j.1 r k f) row.matched.2.2.2.2.symm

theorem unique (part : Partition z d) : Unique z d := by
  intro r s k l f a hk hl eq
  obtain ⟨c,fst⟩ := inside z d cut r k f hk
  obtain ⟨b,snd⟩ := inside z d cut s l a hl
  exact part c b r s k l f a (fst.symm.trans (eq.trans snd))

theorem append (b : D) (part : Partition z d) :
    Partition (DeviceView.add cut z b) d := by
  intro c i r s k l f a eq
  exact part c i r s k l f a (Option.some.inj eq)

theorem extend (part : Partition z d) : Partition (DeviceView.both cut z) d :=
  append _ d cut 1 (append z d cut 0 part)

omit cut in
theorem outside (a : Graph) (m : Direct.Map v d n a.E a.A) :
    Apart (Collate.view a z) d (Union.mapping (Collate.pair g a) true m) := by
  intro r k f s l b _ eq
  unfold output at eq
  rw [Collate.map a z d] at eq
  exact Bool.false_ne_true (congrArg Sigma.fst eq)

omit cut in
theorem tagged (a : Graph) (part : Partition z d) :
    Partition (Collate.view a z) d := by
  intro c i r s k l f b eq
  exact part c i r s k l f b (eq_of_heq (Sigma.mk.inj eq).2)

omit cut in
theorem separated {b : Consumer.Both v n u} {p : Reference.Parts (Consumer.plan b)}
    (rings : Consumer.Rings b) (norm : Reference.Parts.Normalized p) (clk : Consumer.Anchored b p) :
    Partition (Consumer.attach rings norm clk) d := by
  intro c i r s k l f a eq
  have same : Reference.Component.queue d c r = .queue d i s := congrArg Sigma.fst eq
  obtain ⟨_,hc,hr⟩ := Reference.Component.queue.inj same
  subst i
  subst s
  have cell : Q.Cell.output k f = Q.Cell.output l a := eq_of_heq (Sigma.mk.inj eq).2
  exact ⟨rfl,Q.Cell.output.inj cell⟩

#assert_proof_axioms inside
#assert_proof_axioms unique
#assert_proof_axioms extend
#assert_proof_axioms tagged
#assert_proof_axioms separated
#print axioms separated
end Q1.Progress.Output.Dispatch.Live
