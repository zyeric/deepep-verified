import EBBytes
import EBEvening
import O1EndToEnd

/-! An external Direct.Binding fixes its own graph, writers, clocks,
and addresses. Compare its values with the anchored channel execution
on the same row and token. This is not an isomorphism of event sets. -/
namespace Q1.Progress.Output.Evening.Projection
open CommVerify.DeepEP.Normal
open CommVerify.EventGraph
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    {a : Direct.Bytes B d} (z : Projection v n d (Payload.ofBytes a))
    {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {m : Direct.Map v d n E A} (h : Direct.Binding v n a P X m)

structure Agree (w : Safe.Execution z.plan) (row : Direct.Row v d n)
    (j : z.plan.Event row.r) : Prop where
  direct : Direct.Delivered h.cold a P X m row
  fields : Bridge.Fields B d row.item z.plan row.r w j
  channel : (w.run j.1).flow.c = z.clock j.1
  time : ∃ k, Line v d row.r n row.item k ∧
    ((z.plan.chan j.1).stamp row.r j.2).inspect = k.inspect ∧
    (z.clock j.1).last row.r j.2 = k.copy ∧ (z.clock j.1).done row.r j.2 = k.wait ∧
    (z.plan.q j.1 row.r).batch j.2 = taken (v.channel j.1) d row.r (k.finish + 1)
  rdma : ∀ f, X.readValue (m.read row (.rdma f)) =
    Chain.unpack ((z.plan.packed j.1).value row.item.source row.item.ticket) f
  output : ∀ f, X.readValue (m.read row (.output f)) =
    ((w.run j.1).e row.r).readValue (.fetch j.2 f)

theorem agreeAt (w : Safe.Execution z.plan) (clock : ∀ c, (w.run c).flow.c = z.clock c)
    (row : Direct.Row v d n) (j : z.plan.Event row.r)
    (key : Bridge.Matches B d row.item z.plan row.r j) : z.Agree h w row j := by
  have fields := Bridge.fieldsOf w key
  have direct := h.prefix row
  refine ⟨direct,fields,clock _,?_,?_,?_⟩
  · obtain ⟨e,k,actual,matchE,path,inspect,_,last,wait,_,batch⟩ := z.anchored j.1 row.r j.2
    have eq := actual.byKey row.actual (matchE.2.2.2.1.trans key.2.2.2.1.symm)
    subst e
    exact ⟨k,path,inspect,last,wait,batch⟩
  · intro f
    rw [z.wire row key]
    exact direct.values.rdma f
  intro f
  rw [(fields.fetch f).2,z.spec row]
  exact direct.values.output f

theorem compareAt (w : Safe.Execution z.plan) (clock : ∀ c, (w.run c).flow.c = z.clock c)
    (row : Direct.Row v d n) :
    ∃ j, z.Agree h w row j ∧ ∀ i, z.Agree h w row i → i = j := by
  obtain ⟨j,key,unique⟩ := (z.aligned row.r).forward row.actual
  exact ⟨j,z.agreeAt h w clock row j key,fun i hi => unique i hi.fields.matched⟩

theorem compareEach (w : Safe.Execution z.plan) (clock : ∀ c, (w.run c).flow.c = z.clock c)
    (r : R) (j : z.plan.Event r) :
    ∃ e, ∃ p : Actual v d r n e, z.Agree h w ⟨r,e,p⟩ j ∧
      ∀ f, ∀ q : Actual v d r n f, z.Agree h w ⟨r,f,q⟩ j → f = e := by
  obtain ⟨e,p,key,unique⟩ := (z.aligned r).backward j
  exact ⟨e,p,z.agreeAt h w clock ⟨r,e,p⟩ j key,fun f q hf => unique f q hf.fields.matched⟩

theorem attached (g : ∀ c, z.Tx c) (rx : ∀ c r, z.Rx c r) (row : Direct.Row v d n) :
    ∃ j, z.Agree h (z.attach g rx) row j ∧
      ∀ i, z.Agree h (z.attach g rx) row i → i = j :=
  z.compareAt h (z.attach g rx) (fun c => (z.same g rx c).1) row

theorem modeled (prior : D → S → Nat → Nat) (init : D → R → Q.Cell → Nat)
    (row : Direct.Row v d n) :
    ∃ j, z.Agree h (z.model prior init) row j ∧
      ∀ i, z.Agree h (z.model prior init) row i → i = j :=
  z.compareAt h (z.model prior init) (fun _ => rfl) row

#assert_proof_axioms agreeAt
#assert_proof_axioms compareAt
#assert_proof_axioms compareEach
#assert_proof_axioms attached
#assert_proof_axioms modeled
#print axioms attached
#print axioms modeled
end Q1.Progress.Output.Evening.Projection
