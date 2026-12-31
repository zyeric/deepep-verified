import W2POSparseDevice
import W2POSupplied
import W2POPairs

/-! Keep the original two host observers after the local B construction.
The constant-side boundary is only a ceiling proving consistency.
Its tier order is never copied into the final execution. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Sparse
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 3900000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}

section Append
variable (b : Consumer.Both v n u) (y : Original.Programs b) (size : Consumer.Rings b)
    (norm : Original.Standard b y) (clk : Original.Calls b y) (cut : Cut v n)

abbrev initial := (real b y norm clk).view size
noncomputable abbrev shell := DeviceView.bothGraph cut (initial b y size norm clk)
noncomputable abbrev readers := DeviceView.observers cut (initial b y size norm clk)

noncomputable def front : InPlace b (shell b y size norm clk cut) where
  received d := ((DeviceView.both cut (initial b y size norm clk)).port d).capture
  anchored d c := Original.anchored b y clk d c
  visible d := ((DeviceView.both cut (initial b y size norm clk)).port d).timing.link

theorem unique (d : D) : Live.Unique ((front b y size norm clk cut).view size) d := by
  have part : Live.Partition (initial b y size norm clk) d := by
    intro c i r s k l f a eq
    exact Live.separated d size (Original.normalized b y norm) (Original.anchored b y clk)
      c i r s k l f a eq
  exact Live.unique (DeviceView.both cut (initial b y size norm clk)) d cut
    (Live.extend _ d cut part)

theorem eqRun (d : D) : (front b y size norm clk cut).run d = y d := by
  refine Eq.trans ?_ (sameRuns b y norm clk size d)
  apply Reattach.ext
  intro c
  have first := ((front b y size norm clk cut).exactRun size d c).1
  have second := DeviceView.unchanged cut (initial b y size norm clk) d
  have last := ((real b y norm clk).exactRun size d c).1
  exact eq_of_heq (first.trans ((heq_of_eq (congrArg (fun x => x.run c) second)).trans last.symm))
end Append

section Bridge
variable {g : Graph} (z : DeviceView v n u g) (a : Source v n u)

def top (g : Graph) : Boundary g where
  side _ := 2
  bound _ := Or.inr rfl
  rises _ := Nat.le_refl _
  full h := False.elim (Nat.lt_irrefl 2 h)

theorem before : Overlay.Before ((top g).inserted a.g z) (Collate.maps g a.g a.m) :=
  (before_iff_late (top g) z a.g a.m).mpr (fun _ _ _ => rfl)

abbrev bridge := Thin.bridge ((top g).order a.g) (before z a)

theorem cover : Need ((top g).inserted a.g z) (Collate.maps g a.g a.m) (bridge z a).x.cause :=
  (Thin.edge_iff ((top g).order a.g) (before z a) _).mp (fun _ _ e => Hull.add e)

theorem noReturn (i : g.E) (j : a.g.E) :
    ¬ (bridge z a).x.cause (Collate.device g a.g i) (Collate.cells g a.g j) :=
  Thin.no_return (top g) z a.m (before z a) i j
end Bridge

#assert_proof_axioms front
#assert_proof_axioms unique
#assert_proof_axioms eqRun
#assert_proof_axioms top
#assert_proof_axioms before
#assert_proof_axioms cover
#assert_proof_axioms noReturn
#print axioms unique
#print axioms eqRun
#print axioms noReturn
end Q1.Progress.Output.Dispatch.W2PO.Sparse
