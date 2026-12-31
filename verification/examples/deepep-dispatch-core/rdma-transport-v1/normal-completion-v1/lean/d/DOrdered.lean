import DInsertion
import DInPlace

/-! Insert C on the cut between B's ingress and receiver queues,
then use the same graph for the rest of the proof. Preserve both
component orders exactly. No change to either channel computation,
credit state or host observation. -/
namespace Q1.Progress.Output.Dispatch.Ordered
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u) (run : Original.Programs b) (rings : Consumer.Rings b)
    (usual : Original.Standard b run) (clk : Original.Calls b run) (cut : Cut v n)
    (a : Graph)

noncomputable abbrev shell := DeviceView.bothGraph cut (Original.projected b run rings usual clk)

noncomputable def gap : Boundary (shell b run rings usual clk cut) :=
  let z := Original.projected b run rings usual clk
  let edge := Boundary.parts (Original.parts b run)
  let first := edge.append (DeviceView.inventory cut z 0)
  first.append (DeviceView.inventory cut (DeviceView.add cut z 0) 1)

noncomputable abbrev graph := (gap b run rings usual clk cut).woven a

noncomputable abbrev view := (gap b run rings usual clk cut).inserted a
  (Original.withReaders b run rings usual clk cut)

noncomputable abbrev host := (gap b run rings usual clk cut).observing a
  (Original.readers b run rings usual clk cut)

noncomputable def device : InPlace b (graph b run rings usual clk cut a) where
  received d := ((view b run rings usual clk cut a).port d).capture
  anchored d c := Original.anchored b run clk d c
  visible d := ((view b run rings usual clk cut a).port d).timing.link

theorem joint (d c : D) :
    HEq (((view b run rings usual clk cut a).runs d).run c) ((run d).run c) := by
  have before := (gap b run rings usual clk cut).original a
    (Original.withReaders b run rings usual clk cut) d
  exact (heq_of_eq (congrArg (fun z => z.run c) before)).trans
    (Original.exactRun b run rings usual clk cut d c)

theorem unique (d : D) : Live.Unique (view b run rings usual clk cut a) d :=
  (gap b run rings usual clk cut).unique a
    (Live.unique (Original.withReaders b run rings usual clk cut) d cut
      (Live.extend _ d cut (Live.separated d rings
        (Original.normalized b run usual) (Original.anchored b run clk))))

def Bracket {g : Graph} (z : DeviceView v n u g) (fill pull : CellsAt v n g) :=
  ∀ d, ∀ x : Direct.Row v d n, ∀ j t, (z.port d).Evidence x j t →
    ∀ byte f k, g.x.cause ((z.port d).capture.ingress j byte) (fill d x f) ∧
      g.x.cause (pull d x f) ((z.port d).capture.ev j.1 x.r (.put j.2 k))

def stage (g : Graph) (a : Graph) (s : CellsAt v n a) :
    ∀ d, Direct.Row v d n → F → (Collate.graph g a).E :=
  fun d x f => Collate.cells g a (s d x f)

theorem span (fill pull : CellsAt v n a) :
    let g := shell b run rings usual clk cut
    Bracket (view b run rings usual clk cut a) (stage g a fill) (stage g a pull) := by
  dsimp only
  intro d x j _ _ byte f k
  let p := gap b run rings usual clk cut
  let front := (Original.withReaders b run rings usual clk cut).port d
  let i := front.capture.ingress j byte
  let l := front.capture.ev j.1 x.r (.put j.2 k)
  have early : p.side i = 0 := rfl
  have late : p.side l = 2 := rfl
  exact ⟨(p.edges a i l (fill d x f) early late).1,(p.edges a i l (pull d x f) early late).2⟩

#assert_proof_axioms joint
#assert_proof_axioms unique
#assert_proof_axioms span
#print axioms joint
#print axioms span
end Q1.Progress.Output.Dispatch.Ordered
