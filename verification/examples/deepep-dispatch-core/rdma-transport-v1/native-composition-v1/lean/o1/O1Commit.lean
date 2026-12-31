import O1Scatter

/-! Avoid assuming an emitter is already at the right dense address.
First identify reads of the input domain in the original graph. Then
derive the address, separate competing writes and prove readback. -/
namespace Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal
open CommVerify.EventGraph
variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Map v d n E A} {a : Bytes B d} {cold : v.state 0 = Pair.initial B}

structure Memory (cold : v.state 0 = Pair.initial B) (P : Program E A Nat)
    (X : Execution E Nat) (m : Map v d n E A) : Prop where
  rdma : ∀ f, Plane P m (.rdma f)
  slot : ∀ u, Plane P m (.slot u)
  tile : ∀ w, Plane P m (.tile w)
  fetch : ∀ x f, P.access (m.read x (.output f)) = .read
  destination : ∀ x f, P.address (m.read x (.output f)) = m.addr (cell x (.output f))
  emit : ∀ x f, P.access (m.writer x (.output f)) = .write
  regular : ∀ x f, ¬ P.initializes (m.writer x (.output f))
  stores : ∀ x f, ∃ l k, scatter cold X m l x = some k ∧
    P.address (m.writer x (.output f)) = m.addr (.output x.r k f)
  unique : ∀ r r' k k' f f', m.addr (.output r k f) = m.addr (.output r' k' f') →
    r = r' ∧ k = k' ∧ f = f'
  writers : ∀ r k f w, P.access w = .write → P.address w = m.addr (.output r k f) →
    P.initializes w ∨ ∃ y g, w = m.writer y (.output g)

namespace Memory
variable (mem : Memory cold P X m) (ok : Consistent P X) (order : Ordered X m)
    (ops : Operations P X m a)
include mem ok order ops

theorem domainRead (l : ReceiverLane) (x : Row v d n) :
    domain X m l x = x.item.source.val := by
  have slot := mem.slot (.domain l)
  have packet := mem.rdma .domain
  rw [domain,ok.valueAgreement (slot.reader x),slot.current ok order,ops.copy]
  change X.readValue (m.read x (.rdma .domain)) = _
  rw [ok.valueAgreement (packet.reader x),packet.current ok order,ops.pack]
  exact Chain.Packed.domain _ _ _

theorem emitted (x : Row v d n) (f) :
    P.address (m.writer x (.output f)) = m.addr (.output x.r (x.item.row B d x.r) f) := by
  obtain ⟨l,k,address,same⟩ := mem.stores x f
  rw [position cold (mem.domainRead ok order ops l)] at address
  cases Option.some.inj address
  exact same

theorem layout : Layout P m := by
  intro t
  cases t with
  | rdma f => exact mem.rdma f
  | slot u => exact mem.slot u
  | tile w => exact mem.tile w
  | output f =>
    refine ⟨fun x => mem.fetch x f,fun x => mem.emit x f,fun x => mem.regular x f,
      fun x => mem.destination x f,fun x => mem.emitted ok order ops x f,?_⟩
    intro x w write addr
    rcases mem.writers x.r (x.item.row B d x.r) f w write addr with init|⟨y,g,rfl⟩
    · exact .inl init
    · have eq := (mem.emitted ok order ops y g).symm.trans addr
      change m.addr (.output _ _ _) = m.addr (.output x.r (x.item.row B d x.r) f) at eq
      obtain ⟨r,k,rfl⟩ := mem.unique _ _ _ _ _ _ eq
      exact .inr ⟨y,by simp only [cell,Cell.output.injEq]; exact ⟨r,k,trivial⟩,rfl⟩

theorem delivered (x : Row v d n) :
    Observed X m a x ∧
    (∀ l, scatter cold X m l x = some (x.item.row B d x.r)) ∧
    ∀ f, P.address (m.writer x (.output f)) =
      m.addr (.output x.r (x.item.row B d x.r) f) :=
  ⟨observe ok (mem.layout ok order ops) order ops x,
    fun l => position cold (mem.domainRead ok order ops l) x,mem.emitted ok order ops x⟩
end Memory

#assert_proof_axioms Memory.domainRead
#assert_proof_axioms Memory.emitted
#assert_proof_axioms Memory.layout
#assert_proof_axioms Memory.delivered
#print axioms Memory.delivered
end Q1.Progress.Output.Direct
