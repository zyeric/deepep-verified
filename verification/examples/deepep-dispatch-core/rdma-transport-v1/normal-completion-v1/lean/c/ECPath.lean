import ECProvider
import ECFieldsDirect

/-! A read is paired with exactly one local writer. Causality composes
across the path. RF never composes across two different physical cells. -/
namespace EveningC
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal (F Use XWord)
open CommVerify.EventGraph
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {a : Bytes B d} {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Direct.Map v d n E A} {w : Gear v d n E A}

structure Read (P : Program E A Nat) (X : Execution E Nat) (r z : E) (value : Nat) : Prop where
  read : P.access r = .read
  write : P.access z = .write
  same : P.address z = P.address r
  earlier : X.cause z r
  source : X.readsFrom r = z
  loaded : X.readValue r = value
  stored : P.writeValue z = value

theorem readOf {r z : E} {value : Nat} (ok : Consistent P X) (typed : P.access r = .read)
    (prior : X.cause z r) (source : X.readsFrom r = z) (loaded : X.readValue r = value) :
    Read P X r z value := by
  subst z
  exact ⟨typed,ok.rfIsWrite typed,ok.rfSameAddress typed,prior,rfl,loaded,
    (ok.valueAgreement typed).symm.trans loaded⟩

/-- One actual consumer operand, including replicated metadata reads. -/
structure Passage (a : Bytes B d) (P : Program E A Nat) (X : Execution E Nat)
    (m : Direct.Map v d n E A) (w : Gear v d n E A) (x : Row v d n) (u : Use) : Prop where
  landing : Read P X (m.read x (.rdma u.field)) (m.writer x (.rdma u.field)) (a.wire x u.field)
  buffer : Read P X (w.pull x u.field) (w.fill x u.field) (a.wire x u.field)
  target : Read P X (m.read x (.slot u)) (peer m x u.field) (a.wire x u.field)
  inbound : X.cause (m.read x (.rdma u.field)) (w.fill x u.field)
  outbound : X.cause (w.pull x u.field) (peer m x u.field)
  generation : w.tag (X.readsFrom (w.pull x u.field)) = some (group x) ∧
    (w.job x).copy.ordinal = x.item.point.index
  bytes : ∀ z : Fin 4,
    let b := Fields.packet a x (Fields.byte u.field z)
    Nvl.Pack.octet (X.readValue (m.read x (.rdma u.field))) z.val = b ∧
    Nvl.Pack.octet (X.readValue (w.pull x u.field)) z.val = b ∧
    Nvl.Pack.octet (X.readValue (m.read x (.slot u))) z.val = b

structure Hidden (a : Bytes B d) (P : Program E A Nat) (X : Execution E Nat)
    (m : Direct.Map v d n E A) (w : Gear v d n E A) (x : Row v d n) (b : XWord) : Prop where
  copy : Passage a P X m w x (.x b)
  staged : Read P X (m.read x (.tile b)) (m.writer x (.tile b)) (a.wire x (.x b))
  output : Read P X (m.read x (.output (.x b))) (m.writer x (.output (.x b))) (a.wire x (.x b))
  fill : X.cause (m.read x (.slot (.x b))) (m.writer x (.tile b))
  emit : X.cause (m.read x (.tile b)) (m.writer x (.output (.x b)))
  ordered : X.cause (m.writer x (.rdma (.x b))) (m.read x (.output (.x b)))
  bytes : ∀ z : Fin 4, Nvl.Pack.octet (X.readValue (m.read x (.output (.x b)))) z.val =
    Fields.packet a x (Fields.byte (.x b) z)

namespace Provider
variable (h : Provider v n a P X m w)
include h

theorem ordered : Ordered X m := h.edges.ordered h.flight.cold h.flight.ok

theorem passage (x : Row v d n) (u : Use) : Passage a P X m w x u := by
  have ok := h.flight.ok
  have values := (h.binding.prefix x).values
  have ready := h.ordered.supply x
  have rd := values.rdma u.field
  have mid := h.capture x u.field
  have out := values.slot u
  exact ⟨readOf ok ((h.memory.rdma u.field).reader x) (ready _) (values.source _) rd,
    readOf ok (h.flight.buffer.load x _) ((h.flight.supply x _).cause ok) mid.1 mid.2,
    readOf ok ((h.memory.slot u).reader x) (ready (.slot u)) (values.source (.slot u)) out,
    (h.flight.inbound x _).cause ok,(h.links.deposit x _).cause ok,
    ⟨(congrArg w.tag mid.1).trans (h.flight.tagged x _).1,(h.flight.visit x).2.2.1⟩,
    fun z => ⟨Fields.wireByte rd z,Fields.wireByte mid.2 z,Fields.wireByte out z⟩⟩

theorem answer (x : Row v d n) (f : F) :
    Read P X (m.read x (.output f)) (m.writer x (.output f)) (a.value x f) :=
  readOf h.flight.ok (h.memory.fetch x f) (h.ordered.supply x _) (h.fetch x f).1 (h.fetch x f).2

theorem hidden (x : Row v d n) (b : XWord) : Hidden a P X m w x b := by
  have ok := h.flight.ok
  have copy := h.passage x (.x b)
  have values := (h.binding.prefix x).values
  have tile := readOf ok ((h.memory.tile b).reader x) (h.ordered.supply x _)
    (values.source _) (values.tile b)
  have out := h.answer x (.x b)
  rw [Fields.passthrough a x (.x b) (fun _ => by simp)] at out
  have fill := (h.links.receiverFill x b).cause ok
  have emit := (h.links.hidden x b).cause ok
  have first := ok.causeTrans copy.landing.earlier (ok.causeTrans copy.inbound copy.buffer.earlier)
  have next := ok.causeTrans copy.outbound (ok.causeTrans copy.target.earlier fill)
  have last := ok.causeTrans tile.earlier (ok.causeTrans emit out.earlier)
  exact ⟨copy,tile,out,fill,emit,ok.causeTrans first (ok.causeTrans next last),
    Fields.wireByte out.loaded⟩

end Provider

#assert_proof_axioms Provider.passage
#assert_proof_axioms Provider.answer
#assert_proof_axioms Provider.hidden
#print axioms Provider.hidden
end EveningC
