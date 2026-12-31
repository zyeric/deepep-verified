import W2Family
import W2POBoundary
import DSingle

/-! Two observable events suffice. Freeze the shared output mapping,
including B's real emit, and timestamp fill at copy and emit at finish as
in C's clocked horizon. The layer product is consistent but violates this
causal calendar. -/
namespace Q1.Progress.Output.Dispatch.W2
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}

inductive Stamp (s : Source v n u) : s.g.E → Nat → Prop
  | fill {d} (x : Direct.Row v d n) {i : Clocks} (l : EveningC.At x i) (f : F) :
    Stamp s (s.write d x f) i.copy
  | emit {d} (x : Direct.Row v d n) {i : Clocks} (l : EveningC.At x i) (f : F) :
    Stamp s ((s.m d).writer x (.output f)) i.finish

def FitsTime (s : Source v n u) :=
  ∃ seen, Family s.g.p s.g.x (Stamp s) seen

def Tier (s : Source v n u) :=
  ∀ d, ∀ x y : Direct.Row v d n, ∀ f,
    s.g.x.cause (s.write d y f) ((s.m d).writer x (.output f))

theorem block (s : Source v n u) (tier : Tier s) {d} (x y : Direct.Row v d n)
    {i j : Clocks} (l : EveningC.At x i) (r : EveningC.At y j) (lt : i.finish < j.copy) :
    ¬ FitsTime s ∧
    ∀ f, ∀ live : s.g.E → Prop, Past s.g.x live →
      live ((s.m d).writer x (.output f)) → live (s.write d y f) := by
  refine ⟨inversion (mark := Stamp s) s.g.ok (.fill y r .domain) (.emit x l .domain)
    lt (tier d x y .domain),?_⟩
  exact fun f _ past hit => past _ _ (tier d x y f) hit

/-- Use the very constructor of Entrance.concrete with the same
arguments, exposing the missing tier fact. HEq on individual fields is
not used to infer equality of arbitrary carriers. -/
theorem witness (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Q1.Progress.Evening.Provider v n) (done : v.Finished n) (a : Source v n u) :
    ∃ q : Supplied u fit h done, SameGraph u fit h done a q ∧ Tier q.source := by
  let b := channels u h done fit
  let size := rings u h done fit
  let cut := atCut h.cold done
  let y := Ordered.device b (run b) size (standard b) (calls b) cut a.g
  let o := Ordered.host b (run b) size (standard b) (calls b) cut a.g
  let pre := Ordered.before b (run b) size (standard b) (calls b) cut a
  have oldProof := Ordered.original b (run b) size (standard b) (calls b) cut a
  have sep := Ordered.unique b (run b) size (standard b) (calls b) cut a.g
  let front := Original.withReaders b (run b) size (standard b) (calls b) cut
  let p := Ordered.gap b (run b) size (standard b) (calls b) cut
  have apart := fun d => p.apart a.g front (a.m d)
  let q := Overlay.input fit h done y o pre oldProof sep apart
  have result := Overlay.reassembled fit h done y o pre oldProof sep apart
  refine ⟨q,⟨result.1,q.source.traced,HEq.rfl,HEq.rfl,?_⟩,?_⟩
  · intro d
    have eq : q.placed.run d = y.run d :=
      Reattach.ext _ _ (fun c => eq_of_heq (result.2.2.2 d c))
    have same := Ordered.back b (run b) size (standard b) (calls b) cut a.g d
    exact ⟨eq,eq.trans same,HEq.rfl,HEq.rfl,HEq.rfl⟩
  intro d r t f
  have late := (W2PO.before_iff_late p front a.g a.m).mp pre
  exact (W2PO.to_emit p front a.g r f (a.write d t f)).mpr (late d r f)

#assert_proof_axioms block
#assert_proof_axioms witness
#print axioms witness
end Q1.Progress.Output.Dispatch.W2
