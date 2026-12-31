import DSupplied
import DSharedMap
import DPublicSource

/-! This is an application of the fixed-graph API. Its actual graph is
chosen by an explicit construction and includes a model-only local
schedule. The execution is definitionally the same X on both sides. -/
namespace Q1.Progress.Output.Dispatch.Overlay
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 5400000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (fit : ∀ d, Output.Evening.Fits B d)
    (ready : Q1.Progress.Evening.Provider v n) (finish : v.Finished n)
    {g : Graph} (y : InPlace (channels u ready finish fit) g)
    (o : Observers (y.view (rings u ready finish fit)))
    {m : ∀ d, Direct.Map v d n g.E g.A}
    {w : ∀ d, EveningC.Gear v d n g.E g.A}
    (pre : Before (y.view (rings u ready finish fit)) m)
    (actual : ∀ d, EveningC.Provider v n (u.bytes d) g.p g.x (m d) (w d))
    (sep : ∀ d, Live.Unique (y.view (rings u ready finish fit)) d)
    (apart : ∀ d, Live.Apart (y.view (rings u ready finish fit)) d (m d))

noncomputable def input : Supplied u fit ready finish where
  source := Overlay.source (v := v) (n := n) (u := u) (g := g)
    (z := y.view (rings u ready finish fit)) (m := m) (w := w)
    o pre actual (atCut ready.cold finish) sep apart
  placed := (schedule pre).device y
  observers := (schedule pre).observers o
  shares := shared o pre

theorem reassembled :
    let q := input fit ready finish y o pre actual sep apart
    q.Checked ∧ q.source.g.x = g.x ∧
    (∀ d, q.source.m d = Live.mapping o (m d) ∧ q.source.w d = w d ∧
        q.observers.host d = o.host d) ∧
    (∀ d c, HEq ((q.placed.run d).run c) ((y.run d).run c)) := by
  let size := rings u ready finish fit
  let s := schedule pre
  let q := input fit ready finish y o pre actual sep apart
  refine ⟨q.checked,rfl,fun _ => ⟨rfl,rfl,rfl⟩,?_⟩
  intro d c
  have first := ((s.device y).exactRun size d c).1
  have second := (y.exactRun size d c).1
  have agree := (y.view size).same s.inclusion d
  exact first.trans ((heq_of_eq (congrArg (fun x => x.run c) agree)).trans second.symm)

#assert_proof_axioms input
#assert_proof_axioms reassembled
#print axioms reassembled
end Q1.Progress.Output.Dispatch.Overlay
