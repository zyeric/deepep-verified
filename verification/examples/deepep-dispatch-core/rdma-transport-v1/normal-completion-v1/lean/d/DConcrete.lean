import DInterpose
import DPreserved
import DOneGraph
import DPrivate
import DNative

/-! The fixed-graph theorem is inhabited on both domains simultaneously.
The extra local edges are named by Overlay.schedule and are checked
against the already embedded execution. Neither an execution nor the
host results are inputs of this application. -/
namespace Q1.Progress.Output.Dispatch.Entrance
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3300000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (ready : Q1.Progress.Evening.Provider v n) (finish : v.Finished n)
    (a : Source v n u)

def SameGraph (q : Supplied u fit ready finish) : Prop :=
  let b := channels u ready finish fit
  let size := rings u ready finish fit
  let cut := atCut ready.cold finish
  let y := Ordered.device b (run b) size (standard b) (calls b) cut a.g
  let gap := Ordered.shell b (run b) size (standard b) (calls b) cut
  let g := Ordered.graph b (run b) size (standard b) (calls b) cut a.g
  let o := Ordered.host b (run b) size (standard b) (calls b) cut a.g
  let pre := Ordered.before b (run b) size (standard b) (calls b) cut a
  q.Checked ∧ q.source.Traceable ∧
    HEq q.source.g.x g.x ∧ HEq q.source.g.p (Overlay.schedule pre).program ∧
    ∀ d, q.placed.run d = y.run d ∧ q.placed.run d = run b d ∧
      HEq (q.observers.host d) (o.host d) ∧
      HEq (q.source.w d) (Boundary.gear a.g (a.w d) gap) ∧
      HEq (q.source.m d) (Live.mapping o (Collate.maps gap a.g a.m d))

def ActualGraph := ∃ q, SameGraph u fit ready finish a q

theorem concrete :
    ActualGraph u fit ready finish a := by
  let b := channels u ready finish fit
  let size := rings u ready finish fit
  let cut := atCut ready.cold finish
  let y := Ordered.device b (run b) size (standard b) (calls b) cut a.g
  let o := Ordered.host b (run b) size (standard b) (calls b) cut a.g
  let pre := Ordered.before b (run b) size (standard b) (calls b) cut a
  have old := Ordered.original b (run b) size (standard b) (calls b) cut a
  have sep := Ordered.unique b (run b) size (standard b) (calls b) cut a.g
  let front := Original.withReaders b (run b) size (standard b) (calls b) cut
  let sectionAt := Ordered.gap b (run b) size (standard b) (calls b) cut
  have apart := fun d => sectionAt.apart a.g front (a.m d)
  let q := Overlay.input fit ready finish y o pre old sep apart
  have result := Overlay.reassembled fit ready finish y o pre old sep apart
  refine ⟨q,result.1,q.source.traced,HEq.rfl,HEq.rfl,?_⟩
  intro d
  have eq : q.placed.run d = y.run d :=
    Reattach.ext _ _ (fun c => eq_of_heq (result.2.2.2 d c))
  have same := Ordered.back b (run b) size (standard b) (calls b) cut a.g d
  exact ⟨eq,eq.trans same,HEq.rfl,HEq.rfl,HEq.rfl⟩

#assert_proof_axioms concrete
#print axioms concrete
end Q1.Progress.Output.Dispatch.Entrance
