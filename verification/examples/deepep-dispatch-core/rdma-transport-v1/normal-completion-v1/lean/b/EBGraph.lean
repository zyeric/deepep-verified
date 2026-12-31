import EBPlane
import ChainResult

/-! Distinguish a projection of given events from a strengthened model.
The inputs do not include Flow, Ready, Joint or output correctness. The
control reads need numerical endpoints. Both publication and credit can
reuse an endpoint. The read source must be named in this same graph. -/
namespace Q1.Progress.Output.Evening
open CommVerify.DeepEP.Normal
open CommVerify.EventGraph

structure Fabric (a : Chain.Channel) (ch : D) (p : a.Packing) (t : a.Clock) where
  E : D → Type
  graph : ∀ s, a.Plane s (E s)
  land : ∀ s, (graph s).Land ch (p.value s)
  look : ∀ s, (graph s).Look t

/-- One supplied receiver execution. The tail and credit post are
selected by endpoint, never by guessing the time of the first post. -/
structure Receiver (q : Q) (h : q.Valid) (c : Q.Credit) (d : CommVerify.DeepEP.Normal.Input) where
  v : Q.Values q
  e : q.Ex
  ok : Consistent (Q.program d v) e
  tail : ∀ a : q.End, ∃ k : q.Scan, e.readsFrom (.see a) = .post k ∧ q.top k = a.val
  head : ∀ k : q.Scan, ∀ j : q.Wrap, q.contains k j.val →
    ∃ a : q.End, e.readsFrom (.poll j) = .pay a ∧ a.val = c.used k.val
  issue : ∀ k j f, q.contains k j → e.cause (.put j f) (.post k)
  first : ∀ j : q.I, ∀ u, (j.val=0 ∨ q.stop (j.val-1)=j.val) →
    e.cause (.see (h.endpoint j)) (.load j u)
  step : ∀ i j : q.I, ∀ u, i.val+1=j.val → e.cause (.load i u) (.load j u)
  last : ∀ j : q.I, ∀ u, j.val+1=q.batch j → e.cause (.load j u) (.pay (h.endpoint j))
  reserve : ∀ k : q.Wrap, ∀ f, e.cause (.poll k) (.put k.val f)
  rx : Q.Tma.Receiver e
  deliver : ∀ j f, e.cause (.emit j f) (.fetch j f)
  staged : ∀ j w, v.staged j w = e.readValue (.load j (.x w))
  result : ∀ j, v.result j = Q.compute d (fun u => e.readValue (.load j u))
    (fun w => e.readValue (.pull j w))

theorem Receiver.edges {q : Q} {h : q.Valid} {c : Q.Credit} {d}
    (z : Receiver q h c d) : Q.Tma.Edges d h c z.v z.e := by
  refine ⟨z.ok,?_,?_,z.issue,z.first,z.step,z.last,z.reserve,z.rx,z.deliver,z.staged,z.result⟩
  · intro a
    obtain ⟨k,rf,eq⟩ := z.tail a
    rw [z.ok.valueAgreement (r := .see a) rfl,rf]
    exact eq
  · intro k j inBatch
    obtain ⟨a,rf,eq⟩ := z.head k j inBatch
    rw [z.ok.valueAgreement (r := .poll j) rfl,rf]
    exact eq

namespace Fabric
variable {a : Chain.Channel} {ch : D} {p : a.Packing} {t : a.Clock}

def flow (g : Fabric a ch p t) (ok : ∀ r, t.Timed ch r) : a.Flow ch p :=
  ⟨t,ok,g.E,g.graph,g.land,g.look⟩

abbrev Receive (a : Chain.Channel) (h : a.Valid) (p : a.Packing) (r : Chain.Reader) :=
  Receiver (a.queue r) (Q.Record.valid (h.route r).sample.1) (a.path r).out.credit (p.input r)

def attach (h : a.Valid) (g : Fabric a ch p t) (ok : ∀ r, t.Timed ch r)
    (z : ∀ r, Receive a h p r) : a.Joint h ch p :=
  ⟨g.flow ok,fun r => (z r).v,fun r => (z r).e,
    fun r => ((g.flow ok).reduce h _ _ _).mpr (z r).edges⟩

theorem preserves (h : a.Valid) (g : Fabric a ch p t) (ok : ∀ r, t.Timed ch r)
    (z : ∀ r, Receive a h p r) :
    let j := attach h g ok z
    j.flow.c = t ∧ (∀ r, j.e r = (z r).e ∧ j.v r = (z r).v) ∧
    (∀ s, (j.flow.graph s).x = (g.graph s).x) :=
  ⟨rfl,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
end Fabric

namespace Model
variable {a : Chain.Channel} {ch : D} {p : a.Packing} {t : a.Clock}

def fabric (h : a.Valid) (ch : D) (p : a.Packing) (t : a.Clock) (after : Later t)
    (prior : D → Nat → Nat) : Fabric a ch p t where
  E := a.Mem
  graph s := plane ch (p.value s) (prior s) h s t
  land s := land ch (p.value s) (prior s) h s t
  look s := look ch (p.value s) (prior s) h s t after

def values (p : a.Packing) (r : Chain.Reader) (init : Q.Cell → Nat) : Q.Values (a.queue r) :=
  ⟨init,fun j w => Q.wire (p.input r) (a.queue r) j (.x w),Q.answer (p.input r) (a.queue r)⟩

noncomputable def receiver (h : a.Valid) (p : a.Packing) (r : Chain.Reader) (init : Q.Cell → Nat) :
    Fabric.Receive a h p r := by
  let vh := Q.Record.valid (h.route r).sample.1
  let cf := (h.route r).sample.2.2
  let grant := Q.Credit.plan vh cf
  let v := values p r init
  let e := grant.serial (p.input r) v
  have x : Q.Tma.Edges (p.input r) vh (a.path r).out.credit v e :=
    Q.Tma.Edges.witnessFor vh cf _ (p.legal r) init (fun _ => false)
  refine ⟨v,e,x.ok,?_,?_,x.issued,x.first,x.step,x.last,x.reserve,x.rx,x.deliver,x.staged,x.result⟩
  · intro b
    exact ⟨vh.select b,rfl,vh.chosen b⟩
  · intro k j mem
    obtain ⟨b,eq,amount,_⟩ := Q.Credit.actual (x.localRun.run cf) x.cache k j mem
    exact ⟨b,eq,amount⟩

noncomputable def joint (h : a.Valid) (ch : D) (p : a.Packing) (t : a.Clock)
    (ok : ∀ r, t.Timed ch r) (after : Later t) (prior : D → Nat → Nat)
    (init : Chain.Reader → Q.Cell → Nat) : a.Joint h ch p :=
  Fabric.attach h (fabric h ch p t after prior) ok (fun r => receiver h p r (init r))
end Model

#assert_proof_axioms Receiver.edges
#assert_proof_axioms Fabric.attach
#assert_proof_axioms Fabric.preserves
#assert_proof_axioms Model.joint
#print axioms Model.joint
end Q1.Progress.Output.Evening
