import DProject

/-! Pass the exact supplied-graph projection through B's own attach
entry point. Recover both observed endpoints from RF in that projection.
Neither a tail nor a head is assigned a chosen write time from its value.
The result is equality of the original Safe.Execution, including all
event graphs, initialization values and clocks. -/
namespace Q1.Progress.Output.Dispatch.Reattach
open CommVerify.DeepEP.Normal CommVerify.EventGraph
open Q1.Progress.Output.Evening (Fabric)
set_option maxRecDepth 32768
set_option maxHeartbeats 2900000

variable {a : Chain.Channel} {h : a.Valid} {c : D} {p : a.Packing}
    (j : a.Joint h c p)

def tx : Fabric a c p j.flow.c :=
  ⟨j.flow.E,j.flow.graph,j.flow.land,j.flow.look⟩

def timed {t : a.Clock} (eq : j.flow.c = t) : Fabric a c p t := eq ▸ tx j

def rx (r : Chain.Reader) : Fabric.Receive a h p r := by
  have x := (j.flow.reduce h r _ _).mp (j.ready r)
  have y := x.localRun.run (h.route r).sample.2.2
  exact ⟨j.v r,j.e r,x.ok,y.observed,fun k wrap hit => by
    obtain ⟨i,rf,used,_⟩ := Q.Credit.actual y x.cache k wrap hit
    exact ⟨i,rf,used⟩,x.issued,x.first,x.step,x.last,x.reserve,x.rx,x.deliver,x.staged,x.result⟩

theorem leftInverse {t : a.Clock} (eq : j.flow.c = t) (ok : ∀ r, t.Timed c r) :
    Fabric.attach h (timed j eq) ok (rx j) = j := by
  subst t
  rfl

#assert_proof_axioms tx
#assert_proof_axioms rx
#assert_proof_axioms leftInverse
#print axioms leftInverse
end Q1.Progress.Output.Dispatch.Reattach
