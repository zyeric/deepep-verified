import DFused
import DProbe
import DWrapEnd
import DLookup

/-! Force the positive checks onto the actual supplied observers.
No ideal-cell observer is used to populate this result. -/
namespace Q1.Progress.Output.Dispatch.Wrap
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000
variable {n : Nat} {g : Graph} {z : DeviceView v n input g} {o : Observers z}
    {m : ∀ d, Direct.Map v d n g.E g.A} {fill pull : CellsAt v n g}

def AtColumn (z : DeviceView v n input g) (o : Observers z)
    (m : ∀ d, Direct.Map v d n g.E g.A) (fill pull : CellsAt v n g)
    {d : D} (y : Direct.Row v d n) (x : Clocks) :=
  ∃ j t, Through z o (m d) y j x t (fill d y) (pull d y) ∧
    Through z o (Live.all o m d) y j x t (fill d y) (pull d y)

theorem atColumn (supply : Live.Fused z o m fill pull) {d : D}
    (y : Direct.Row v d n) {x : Clocks} (l : Line v d y.r n y.item x) :
    AtColumn z o m fill pull y x := by
  obtain ⟨j,w,t,h⟩ := supply.provider.each d y
  obtain ⟨k,b,s,p⟩ := supply.shared.each d y
  have eq := h.row.once k b p.row.result
  have jf := eq.1
  have wf := eq.2
  subst k
  subst b
  have unique := h.unique _ p.batch
  subst s
  have same := h.row.result.controls.line.unique l
  subst w
  exact ⟨j,t,h,p⟩

structure Exercise (z : DeviceView v n input g) (o : Observers z)
    (m : ∀ d, Direct.Map v d n g.E g.A) (fill pull : CellsAt v n g) : Prop where
  observed : ∀ d, Probe o d
  eight : ∀ c d s, ∃ e x, ∃ col : Column n c d s e x,
    AtColumn z o m fill pull ⟨7,e,col.actual⟩ x
  separated : ∀ c d, ∃ s e x, ∃ col : Column n c d s e x,
    e.point.index = 9 ∧ (e.ticket%4,e.ticket/4) = (0,1) ∧
    (e.point.index%4,e.point.index/4) = (1,2) ∧
    AtColumn z o m fill pull ⟨7,e,col.actual⟩ x
  absent : ∀ d s t f, Lookup.answer o d 7 s t f = none ↔ ¬ wants B d 7 s t

theorem exercise (h : Live.Fused z o m fill pull) : Exercise z o m fill pull := by
  obtain ⟨_,ok,_⟩ := h.simultaneous
  refine ⟨measured ok.result,?_,?_,fun d s t f => Lookup.miss o d 7 s t f⟩
  · intro c d s
    obtain ⟨e,x,col⟩ := witness ok.result.cut c d s
    exact ⟨e,x,col,atColumn h _ col.line⟩
  · intro c d
    obtain ⟨s,e,x,col,pos,q,j⟩ := generations ok.result.cut c d
    exact ⟨s,e,x,col,pos,q,j,atColumn h _ col.line⟩

#assert_proof_axioms atColumn
#assert_proof_axioms exercise
#print axioms exercise
end Q1.Progress.Output.Dispatch.Wrap
