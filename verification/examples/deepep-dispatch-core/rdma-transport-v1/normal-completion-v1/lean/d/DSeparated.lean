import DNative
import DSample
import DFinalize
import DExercise

/-! Same components and return data, no cross-component order.
This weaker graph is a control for the strengthened interleaving.
It cannot supply the cross-event path used by the positive theorem. -/
namespace Q1.Progress.Output.Dispatch.Wrap.Separate
open CommVerify.DeepEP.Normal
open Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 3400000

theorem unordered (g a : Graph) (x : g.E) (y : a.E) :
    ¬ (Collate.graph g a).x.cause (Collate.device g a x) (Collate.cells g a y) := by
  rintro (lt|eq)
  · exact Nat.lt_irrefl 0 lt
  · cases eq

variable {n : Nat} (b : Consumer.Both v n input) (rings : Consumer.Rings b)
    (cut : Cut v n) (a : Source v n input)

def Apart :=
  let y := run b
  let norm := standard b
  let clk := calls b
  let g := Original.device b y rings norm clk cut
  let z := Original.together b y rings norm clk cut a.g
  let o := Original.observe b y rings norm clk cut a.g
  let left := Original.stage g a.g a.write
  let right := Original.stage g a.g a.read
  Original.Verified b y rings norm clk cut a.g a.m a.write a.read ∧
    Exercise z o (Collate.maps g a.g a.m) left right ∧
    ∀ d, ∀ x : Direct.Row v d n, ∀ j : (z.plan d).Event x.r,
      ∀ byte f, ¬(Collate.graph g a.g).x.cause ((z.port d).capture.ingress j byte) (left d x f)

theorem exhibit (ready : Q1.Progress.Evening.Provider v n) : Apart b rings cut a := by
  have h := Original.verify b (run b) rings (standard b) (calls b) cut a.g a.m a.write a.read
    ready a.bindings a.stored
  refine ⟨h,exercise h.fields,?_⟩
  intro d x j byte f
  exact unordered _ a.g
    (((Original.withReaders b (run b) rings (standard b) (calls b) cut).port d).capture.ingress j byte)
    (a.write d x f)

theorem control :
    ∃ n, ∃ h : Q1.Progress.Evening.Provider v n, ∃ s : v.Finished n,
    ∃ fit : ∀ d, Output.Evening.Fits B d, ∃ a : Source v n input,
      Apart (channels input h s fit) (Entrance.rings input h s fit) (atCut h.cold s) a := by
  obtain ⟨n,cut,_⟩ := common (v := v) rfl fair
  have h : Q1.Progress.Evening.Provider v n := Q1.Progress.Evening.actual B n
  obtain ⟨a⟩ := realize input cut.cold n
  exact ⟨n,h,cut.done,Dispatch.enough (by decide +kernel),a,exhibit _ _ _ _ h⟩

#assert_proof_axioms unordered
#assert_proof_axioms exhibit
#assert_proof_axioms control
#print axioms control
end Q1.Progress.Output.Dispatch.Wrap.Separate
