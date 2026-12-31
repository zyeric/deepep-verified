import DOrdering
import DConnection
import DXFlow

/-! End-to-end X data path. Keep the byte ingress, private cell,
receiver events and host as separate events. The private fill-to-pull
edge must be justified independently of the observed bit pattern. -/
namespace Q1.Progress.Output.Dispatch.Ordered
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {o : Observers z}
    {m : ∀ d, Direct.Map v d n g.E g.A} {fill pull : CellsAt v n g}

def XFlow (z : DeviceView v n u g) (o : Observers z)
    (m : ∀ d, Direct.Map v d n g.E g.A) (fill pull : CellsAt v n g) :=
  ∀ d, ∀ x : Direct.Row v d n, ∃ j t i,
    Through z o (m d) x j t i (fill d x) (pull d x) ∧
    let y := (z.port d).capture
    let event := y.ev j.1 x.r
    ∀ byte w, let f := F.x w
    g.x.cause (y.ingress j byte) (fill d x f) ∧
    g.x.cause (fill d x f) (pull d x f) ∧
    g.x.cause (pull d x f) (event (.put j.2 f)) ∧
    g.x.cause (event (.put j.2 f)) (event (.load j.2 (.x w))) ∧
    g.x.cause (event (.load j.2 (.x w))) (event (.fill j.2 w)) ∧
    g.x.cause (event (.fill j.2 w)) (event (.pull j.2 w)) ∧
    g.x.cause (event (.pull j.2 w)) (event (.emit j.2 f)) ∧
    g.x.cause (event (.emit j.2 f)) (event (.fetch j.2 f)) ∧
    g.x.cause (event (.emit j.2 f)) (DHost.sample (o.host d) x f) ∧
    g.x.cause (y.ingress j byte) (DHost.sample (o.host d) x f)

theorem path (rich : EndToEnd z o m fill pull) (around : Bracket z fill pull)
    (localOrder : Private g fill pull) : XFlow z o m fill pull := by
  obtain ⟨_,joined⟩ := rich.final.together
  intro d x
  obtain ⟨j,t,i,through⟩ := rich.each d x
  refine ⟨j,t,i,through,?_⟩
  dsimp only
  intro byte w
  have cut := joined.result.cut
  let cap := (z.port d).capture
  obtain ⟨first,last⟩ := around d x j t through.row.result byte (.x w) (.x w)
  have inner := localOrder d x w
  obtain ⟨land,ready,copy⟩ := cap.received j w
  exact ⟨first,inner,last,cap.forward j (.x w) (.x w),land,ready,copy,cap.fetchAfter j (.x w),
    through.row.visible cut (.x w),g.ok.causeTrans first (g.ok.causeTrans inner
      (g.ok.causeTrans last (through.row.afterPut cut w)))⟩

variable {b : Consumer.Both v n u} {run : Original.Programs b} {rings : Consumer.Rings b}
    {usual : Original.Standard b run} {clk : Original.Calls b run} {cut : Cut v n}
    {a : Graph} {maps : ∀ d, Direct.Map v d n a.E a.A} {w r : CellsAt v n a}

theorem Connected.flow (h : Connected b run rings usual clk cut a maps w r)
    (privateEdge : Private a w r) :
    let front := shell b run rings usual clk cut
    let o := host b run rings usual clk cut a
    XFlow (view b run rings usual clk cut a) o (Live.all o (Collate.maps front a maps))
      (stage front a w) (stage front a r) :=
  path h.fields.shared h.order (fun d x f => (h.original.2.1 _ _).mpr (privateEdge d x f))

#assert_proof_axioms path
#assert_proof_axioms Connected.flow
#print axioms Connected.flow
end Q1.Progress.Output.Dispatch.Ordered
