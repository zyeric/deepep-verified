import DFixed

/-! Relate whole-cell private staging to the actual receiver stores,
loads, staging and scatter arithmetic. The identity of each RF edge
is local to the corresponding observation. Value agreement imposes
no cross-description event equality. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2300000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {g : Graph}
    {a : Direct.Bytes B d} {ch : D → Chain.Channel} {h : Ledger v n d ch}
    {z : PortView g a h} {x : Direct.Row v d n} {j : (DLayout.plan a h.layout).Event x.r}
    {t : Clocks}

namespace Capture
variable {p : Safe.Plan} (y : Capture g p) {r : R} (k : p.Event r)

theorem put (u : Use) :
    g.p.writeValue (y.ev k.1 r (.put k.2 u.field)) =
      g.x.readValue (y.ev k.1 r (.load k.2 u)) := by
  have seen := (y.device k.1 r).place.reader (r := .load k.2 u) rfl
  have read := g.ok.valueAgreement seen
  have rf := (y.load k u).1
  exact ((congrArg g.p.writeValue rf).symm.trans read.symm)

theorem fill (w : XWord) :
    g.p.writeValue (y.ev k.1 r (.fill k.2 w)) =
      g.x.readValue (y.ev k.1 r (.load k.2 (.x w))) :=
  ((y.device k.1 r).place.stores (.fill k.2 w) rfl).trans
    ((y.protocol k.1 r).staged k.2 w)

theorem arithmetic (f : F) :
    g.p.writeValue (y.ev k.1 r (.emit k.2 f)) =
      Q.compute (p.input r) (fun u => g.x.readValue (y.ev k.1 r (.load k.2 u)))
        (fun w => g.x.readValue (y.ev k.1 r (.pull k.2 w))) f :=
  ((y.device k.1 r).place.stores (.emit k.2 f) rfl).trans
    (congrFun ((y.protocol k.1 r).compute k.2) f)
end Capture

structure Passage (z : PortView g a h) (x : Direct.Row v d n)
    (j : (DLayout.plan a h.layout).Event x.r) (t : Clocks) (fill pull : F → g.E) : Prop where
  original : z.Evidence x j t
  source : ∀ f, g.x.readsFrom (pull f) = fill f
  capture : ∀ f, g.x.readValue (pull f) = Compare.raw z j f
  put : ∀ u : Use, g.p.writeValue (z.capture.ev j.1 x.r (.put j.2 u.field)) =
    g.x.readValue (pull u.field)
  load : ∀ u : Use, g.x.readValue (z.capture.ev j.1 x.r (.load j.2 u)) =
    g.x.readValue (pull u.field)
  tile : ∀ w, g.p.writeValue (z.capture.ev j.1 x.r (.fill j.2 w)) =
    g.x.readValue (pull (.x w)) ∧
      g.x.readValue (z.capture.ev j.1 x.r (.pull j.2 w)) = g.x.readValue (pull (.x w))
  emit : ∀ f, g.p.writeValue (z.capture.ev j.1 x.r (.emit j.2 f)) =
    Q.compute (a.input x.r) (fun u => g.x.readValue (pull u.field))
      (fun w => g.x.readValue (pull (.x w))) f

theorem passage {fill pull : F → g.E} (row : z.Evidence x j t)
    (stored : ∀ f, g.x.readsFrom (pull f) = fill f ∧ g.x.readValue (pull f) = a.wire x f) :
    Passage z x j t fill pull := by
  have load (u : Use) := (row.data.queue u).2.trans (stored u.field).2.symm
  have tile (w : XWord) := (row.data.staged w).2.trans (stored (.x w)).2.symm
  refine ⟨row,fun f => (stored f).1,?_,?_,load,?_,?_⟩
  · intro f
    exact (stored f).2.trans (congrFun (Compare.unpack row).symm f)
  · intro u
    exact (z.capture.put j u).trans (load u)
  · intro w
    exact ⟨(z.capture.fill j w).trans (load (.x w)),tile w⟩
  · intro f
    rw [z.capture.arithmetic,funext load,funext tile] <;> rfl

#assert_proof_axioms Capture.put
#assert_proof_axioms Capture.fill
#assert_proof_axioms Capture.arithmetic
#assert_proof_axioms passage
#print axioms passage
end Q1.Progress.Output.Dispatch
