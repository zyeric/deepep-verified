import DFixed

/-! If the physical output addresses really agree, a single existing
host barrier serves *both* projections. No address equality is inferred
from matching values or from the disjoint reference product. -/
namespace Q1.Progress.Output.Dispatch.Stack
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {o : Observers z} {tr : Streams v}
    {m : ∀ d, Direct.Map v d n g.E g.A} {d : D}

abbrev output (z : DeviceView v n u g) (d : D) := (z.port d).capture.map v n d

def Shares (z : DeviceView v n u g) (m : ∀ d, Direct.Map v d n g.E g.A) :=
  ∀ d, ∀ x : Direct.Row v d n, ∀ f,
    (m d).addr (Direct.cell x (.output f)) = (output z d).addr (Direct.cell x (.output f))

namespace Joined
variable (h : Joined z o tr g.p g.x m) (s : Shares z m)
include h s

theorem identical (x : Direct.Row v d n) (f : F) :
    (m d).writer x (.output f) = (output z d).writer x (.output f) ∧
    g.x.readsFrom ((m d).read x (.output f)) = g.x.readsFrom ((output z d).read x (.output f)) := by
  obtain ⟨j,_,row,_,_⟩ := h.correspondence d x
  have cut := h.result.cut
  have walk := DLayout.aligned (u.bytes d) (z.controls d).layout cut.cold
    cut.done.complete (z.controls d).votes x.r
  have active := (DLayout.byRow_iff walk _ j).mpr row.result.positions.matched.2.2.2.2.symm
  obtain ⟨addr,wr,rd⟩ := (z.port d).capture.locations (x := x) active f
  unfold output
  rw [wr,rd]
  exact Compare.sameWriter (h.cells d) row.result f ((s d x f).trans addr)

theorem oneReader (d : D) : DHost.Reader g.p g.x (m d) (o.host d) := by
  constructor
  · intro x f
    have a := (o.ordered d).cell x f
    exact ⟨a.read,a.address.trans (s d x f).symm⟩
  · intro x f
    rw [(h.identical s x f).1]
    exact (o.ordered d).sync x f

theorem observed (x : Direct.Row v d n) (f : F) :
    DHost.Seen g.x (m d) (o.host d) (u.bytes d) x f ∧
    DHost.Seen g.x (output z d) (o.host d) (u.bytes d) x f ∧
    g.x.readsFrom (DHost.sample (o.host d) x f) = g.x.readsFrom ((m d).read x (.output f)) := by
  have obs := DHost.see (h.cells d) (h.oneReader s d) x f
  obtain ⟨_,_,row⟩ := h.result.rows d x
  exact ⟨obs,row.read f,obs.source.trans (((h.cells d).prefix x).values.source _).symm⟩

#assert_proof_axioms identical
#assert_proof_axioms oneReader
#assert_proof_axioms observed
#print axioms observed
end Joined
end Q1.Progress.Output.Dispatch.Stack
