import DHostGap
import DRestrict

/-! Every existing component image embeds unchanged in the extension.
The equality includes the complete local execution, even the RF function
on nonreads. It does not rely on a second successful run. -/
namespace Q1.Progress.Output.DHost
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph
open Direct (Row Map)
open _root_.Q1.Progress.Output.Dispatch (Graph Image)

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {E A : Type} {p : Program E A Nat} {g : Graph} {m : Map v d n g.E g.A}

/-- This extensionality principle uses the actual source selected from
the subprogram, with injectivity of the image as its only uniqueness input. -/
theorem sameRun {g' : Graph} (z : Image g p) (w : Image g' p) (keep : g.E → g'.E)
    (event : ∀ i, w.event i = keep (z.event i))
    (source : ∀ e, g'.x.readsFrom (keep e) = keep (g.x.readsFrom e))
    (value : ∀ e, g'.x.readValue (keep e) = g.x.readValue e)
    (co : ∀ i j, g'.x.coherence (keep i) (keep j) ↔ g.x.coherence i j)
    (cause : ∀ i j, g'.x.cause (keep i) (keep j) ↔ g.x.cause i j) :
    w.localRun = z.localRun := by
  have rf : w.localRun.readsFrom = z.localRun.readsFrom := by
    funext i
    by_cases rd : p.access i = .read
    · apply w.inj
      exact (w.actual rd).trans ((congrArg g'.x.readsFrom (event i)).trans
        ((source _).trans ((congrArg keep (z.actual rd)).symm.trans (event _).symm)))
    · simp only [Dispatch.Image.localRun,dite_eq_right rd]
  have values : w.localRun.readValue = z.localRun.readValue := by
    funext i
    exact (congrArg g'.x.readValue (event i)).trans (value _)
  have coherence : w.localRun.coherence = z.localRun.coherence := by
    funext i j
    change g'.x.coherence (w.event i) (w.event j) = g.x.coherence (z.event i) (z.event j)
    rw [event i,event j]
    exact propext (co _ _)
  have causality : w.localRun.cause = z.localRun.cause := by
    funext i j
    change g'.x.cause (w.event i) (w.event j) = g.x.cause (z.event i) (z.event j)
    rw [event i,event j]
    exact propext (cause _ _)
  change Execution.mk w.localRun.readsFrom w.localRun.readValue
      w.localRun.coherence w.localRun.cause =
    Execution.mk z.localRun.readsFrom z.localRun.readValue
      z.localRun.coherence z.localRun.cause
  rw [rf,values,coherence,causality]

namespace Append

noncomputable def graph (g : Graph) {m : Map v d n g.E g.A}
    (inv : Inventory g.p g.x m) : Graph :=
  ⟨Node g.E,Option g.A,program g.p m,execution g.p g.x m,consistent inv⟩

noncomputable def image (z : Image g p) (inv : Inventory g.p g.x m) :
    Image (graph g inv) p where
  event i := Node.keep (z.event i)
  addr a := some (z.addr a)
  inj := fun eq => z.inj (Node.keep.inj eq)
  separate := fun eq => z.separate (Option.some.inj eq)
  typed := z.typed
  located i := congrArg some (z.located i)
  stores := z.stores
  init := z.init
  ordered := z.ordered
  release := z.release
  acquire := z.acquire
  scope := z.scope
  cover := by
    intro i w wr loc
    rcases writer (P := g.p) (m := m) (i := w) wr with rfl|⟨j,rfl,wj⟩
    · contradiction
    · obtain ⟨k,eq⟩ := z.cover i j wj (Option.some.inj loc)
      exact ⟨k,congrArg Node.keep eq⟩

theorem localRun (z : Image g p) (inv : Inventory g.p g.x m) :
    (image z inv).localRun = z.localRun :=
  sameRun z (image z inv) Node.keep (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
end Append

namespace Gap
open _root_.Q1.Progress.Output.DHost.Append (Node)

variable {x : Row v d n} {f : F} {old : g.E}

noncomputable def graph (g : Graph) (off : Drop) {m : Map v d n g.E g.A}
    {x : Row v d n} {f : F} {old : g.E}
    (inv : Inventory g.p g.x m) (alt : Alternative g.p m x f old) : Graph :=
  ⟨Node g.E,Option g.A,program off g.p m,execution off g.p g.x m x f old,
    consistent off inv alt⟩

noncomputable def image (off : Drop) (z : Image g p) (inv : Inventory g.p g.x m)
    (alt : Alternative g.p m x f old) : Image (graph g off inv alt) p where
  event i := Node.keep (z.event i)
  addr a := some (z.addr a)
  inj := fun eq => z.inj (Node.keep.inj eq)
  separate := fun eq => z.separate (Option.some.inj eq)
  typed := z.typed
  located i := congrArg some (z.located i)
  stores := z.stores
  init := z.init
  ordered := fun edge => ⟨z.ordered edge,Iff.rfl⟩
  release := z.release
  acquire := z.acquire
  scope := z.scope
  cover := (Append.image z inv).cover

theorem localRun (off : Drop) (z : Image g p) (inv : Inventory g.p g.x m)
    (alt : Alternative g.p m x f old) :
    (image off z inv alt).localRun = z.localRun :=
  sameRun z (image off z inv alt) Node.keep (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => Iff.rfl) (fun _ _ => ⟨And.left,fun edge => ⟨edge,Iff.rfl⟩⟩)
end Gap

#assert_proof_axioms sameRun
#assert_proof_axioms Append.graph
#assert_proof_axioms Append.image
#assert_proof_axioms Append.localRun
#assert_proof_axioms Gap.graph
#assert_proof_axioms Gap.image
#assert_proof_axioms Gap.localRun
#print axioms sameRun
#print axioms Append.graph
#print axioms Append.image
#print axioms Append.localRun
#print axioms Gap.graph
#print axioms Gap.image
#print axioms Gap.localRun
end Q1.Progress.Output.DHost
