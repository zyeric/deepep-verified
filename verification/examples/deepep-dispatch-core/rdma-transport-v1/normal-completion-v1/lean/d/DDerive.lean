import DOrdered
import DFused

/-! The lifting argument is local to the graph boundary. Keep the graph
abstract here, so alignment never requires reducing the full channel,
controller or observer constructions. -/
namespace Q1.Progress.Output.Dispatch.Boundary
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} (p : Boundary g) (a : Graph)
    (m : ∀ d, Direct.Map v d n a.E a.A) (fill pull : CellsAt v n a)

theorem preserve :
    (∀ y, (p.woven a).x.readsFrom (Collate.cells g a y) =
      Collate.cells g a (a.x.readsFrom y) ∧
      (p.woven a).x.readValue (Collate.cells g a y) = a.x.readValue y) ∧
    (∀ i j, (p.woven a).x.cause (Collate.cells g a i) (Collate.cells g a j) ↔ a.x.cause i j) ∧
    (∀ i j, (p.woven a).x.cause (Collate.device g a i) (Collate.device g a j) ↔ g.x.cause i j) :=
  ⟨fun _ => ⟨rfl,rfl⟩,fun i j => p.internal a (i := true) (x := i) (y := j),
    fun i j => p.internal a (i := false) (x := i) (y := j)⟩

theorem derive (z : DeviceView v n u g) (o : Observers z) (cut : Cut v n)
    (allowed : Q1.Progress.Evening.Provider v n)
    (cells : ∀ d, Direct.Binding v n (u.bytes d) a.p a.x (m d))
    (stored : ∀ d, ∀ x : Direct.Row v d n, ∀ f,
        a.x.readsFrom (pull d x f) = fill d x f ∧ a.x.readValue (pull d x f) = (u.bytes d).wire x f)
    (unique : ∀ d, Live.Unique (p.inserted a z) d) :
    Live.Fused (p.inserted a z) (p.observing a o) (Collate.maps g a m)
      (Ordered.stage g a fill) (Ordered.stage g a pull) := by
  have matched := recorded (m := Collate.maps g a m) (P := (p.woven a).p) (X := (p.woven a).x)
    cut.done allowed (p.observing a o) (fun d => p.cells a (cells d))
  refine Live.fused matched unique (fun d => p.apart a z (m d)) ?_
  intro d x f
  have keep := (p.preserve a).1 (pull d x f)
  exact ⟨keep.1.trans (congrArg (Collate.cells g a) (stored d x f).1),
    keep.2.trans (stored d x f).2⟩

#assert_proof_axioms preserve
#assert_proof_axioms derive
#print axioms derive
end Q1.Progress.Output.Dispatch.Boundary
