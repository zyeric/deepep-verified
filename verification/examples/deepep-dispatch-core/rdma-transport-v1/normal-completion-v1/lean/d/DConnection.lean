import DDerive

/-! End-to-end customer on one graph with the inserted component. The
only derived output read of the new cell map is the actual host event.
The original two fetches survive alongside it. -/
namespace Q1.Progress.Output.Dispatch.Ordered
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3800000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    (b : Consumer.Both v n u) (run : Original.Programs b) (rings : Consumer.Rings b)
    (usual : Original.Standard b run) (clk : Original.Calls b run) (cut : Cut v n)
    (a : Graph) (m : ∀ d, Direct.Map v d n a.E a.A)
    (fill pull : CellsAt v n a)

structure Connected : Prop where
  correct : ∀ d, Safe.Correct (run d)
  unchanged : ∀ d c, HEq (((view b run rings usual clk cut a).runs d).run c) ((run d).run c)
  original : let g := shell b run rings usual clk cut
             let h := graph b run rings usual clk cut a
             (∀ y, h.x.readsFrom (Collate.cells g a y) = Collate.cells g a (a.x.readsFrom y) ∧
               h.x.readValue (Collate.cells g a y) = a.x.readValue y) ∧
             (∀ i j, h.x.cause (Collate.cells g a i) (Collate.cells g a j) ↔ a.x.cause i j) ∧
             (∀ i j, h.x.cause (Collate.device g a i) (Collate.device g a j) ↔ g.x.cause i j)
  fields : let g := shell b run rings usual clk cut
           Live.Fused (view b run rings usual clk cut a) (host b run rings usual clk cut a)
             (Collate.maps g a m) (stage g a fill) (stage g a pull)
  order : let g := shell b run rings usual clk cut
          Bracket (view b run rings usual clk cut a) (stage g a fill) (stage g a pull)

theorem connect (allowed : Q1.Progress.Evening.Provider v n)
    (cells : ∀ d, Direct.Binding v n (u.bytes d) a.p a.x (m d))
    (stored : ∀ d, ∀ x : Direct.Row v d n, ∀ f,
        a.x.readsFrom (pull d x f) = fill d x f ∧ a.x.readValue (pull d x f) = (u.bytes d).wire x f) :
    Connected b run rings usual clk cut a m fill pull :=
  ⟨fun d => Safe.safety (run d),joint b run rings usual clk cut a,
    (gap b run rings usual clk cut).preserve a,
    (gap b run rings usual clk cut).derive a m fill pull
      (Original.withReaders b run rings usual clk cut)
      (Original.readers b run rings usual clk cut)
      cut allowed cells stored (unique b run rings usual clk cut a),
    span b run rings usual clk cut a fill pull⟩

#assert_proof_axioms connect
#print axioms connect
end Q1.Progress.Output.Dispatch.Ordered
