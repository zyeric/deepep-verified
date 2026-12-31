import DResult
import DHostMap

/-! Add both distinct host observers to one graph. Extending the second
destination cannot undo readback on the first. Both device projections,
including the original executions and all event identities, survive.
No existing device event is equated with an appended read. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal
open DHost.Append (Node)
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
  {g g' : Graph} {d : D} {ch : D → Chain.Channel} {a : Direct.Bytes B d}
  {h : Ledger v n d ch}

namespace PortView
def move (z : PortView g a h) (i : DHost.Inclusion g g') : PortView g' a h where
  capture := i.capture z.capture
  timing := by
    refine ⟨fun l m => z.timing.clocks l m,?_⟩
    intro r j b f
    have ev : (i.capture z.capture).ingress j b = i.keep (z.capture.ingress j b) :=
      (i.ingress (z.capture.network j.1) _ r true _ b).2
    rw [ev,i.ev]
    exact (i.cause _ _).mpr (z.timing.link j b f)
end PortView

namespace DeviceView
variable (cut : Cut v n) (z : DeviceView v n u g)

def move (i : DHost.Inclusion g g') : DeviceView v n u g' :=
  ⟨z.ch,z.controls,fun d => (z.port d).move i⟩

theorem same (i : DHost.Inclusion g g') (d : D) : (z.move i).runs d = z.runs d :=
  i.execution (z.port d).capture

include cut in
theorem inventory (d : D) :
    DHost.Inventory g.p g.x ((z.port d).capture.map v n d) :=
  ((z.port d).finished cut.cold cut.done.complete).2.2

noncomputable abbrev nextGraph (d : D) :=
  DHost.Append.graph g (inventory cut z d)

noncomputable def add (d : D) : DeviceView v n u (nextGraph cut z d) :=
  z.move (DHost.Append.inclusion g (inventory cut z d))

theorem remap (c d : D) :
    (((add cut z c).port d).capture.map v n d) =
      DHost.Append.mapping ((z.port d).capture.map v n d) :=
  (DHost.Append.inclusion g (inventory cut z c)).remap (z.port d).capture some
    (fun _ _ _ => rfl) v n d

def Separate (z : DeviceView v n u g) (d : D) (host : DHost.Host g.E) :=
  DHost.Reader g.p g.x ((z.port d).capture.map v n d) host ∧
    ∀ (x : Direct.Row v d n) f, DHost.sample host x f ≠
      ((z.port d).capture.map v n d).read x (.output f)

theorem added (d : D) :
    (add cut z d).Separate d (DHost.Append.host g.E) := by
  unfold Separate
  rw [remap]
  exact ⟨DHost.Append.readerAt (DHost.Append.consistent (inventory cut z d)),
    DHost.Append.independent _⟩

def keep (host : DHost.Host g.E) : DHost.Host (Node g.E) :=
  fun r k f => .keep (host r k f)

theorem kept {host : DHost.Host g.E} (c : D) (prev : z.Separate d host) :
    (add cut z c).Separate d (keep (g := g) host) := by
  unfold Separate
  rw [remap]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x f
    exact ⟨(prev.1.cell x f).read,congrArg some (prev.1.cell x f).address⟩
  · intro x f
    exact DHost.Append.keepLink ((z.port c).capture.map v n c) (prev.1.sync x f)
  · intro x f eq
    exact prev.2 x f (Node.keep.inj eq)

noncomputable abbrev bothGraph := nextGraph cut (add cut z 0) 1
noncomputable abbrev both : DeviceView v n u (bothGraph cut z) := add cut (add cut z 0) 1

theorem unchanged (d : D) : (both cut z).runs d = z.runs d :=
  ((add cut z 0).same (DHost.Append.inclusion _ (inventory cut (add cut z 0) 1)) d).trans
    (z.same (DHost.Append.inclusion _ (inventory cut z 0)) d)

noncomputable def observers : Observers (both cut z) := by
  let whereAt : D → DHost.Host (bothGraph cut z).E :=
    fun d => if d = 0 then keep (g := nextGraph cut z 0) (DHost.Append.host g.E)
             else DHost.Append.host (nextGraph cut z 0).E
  have ok (d : D) : (both cut z).Separate d (whereAt d) := by
    rcases two d with rfl | rfl
    · exact kept cut (add cut z 0) 1 (added cut z 0)
    · exact added cut (add cut z 0) 1
  exact ⟨whereAt,fun d => (ok d).1,fun d => (ok d).2⟩

theorem readback (tr : Streams v) :
    (∀ d, (both cut z).runs d = z.runs d) ∧
    (both cut z).Conclusion (observers cut z) tr :=
  ⟨unchanged cut z,endToEnd cut tr (observers cut z)⟩

#assert_proof_axioms kept
#assert_proof_axioms observers
#assert_proof_axioms unchanged
#assert_proof_axioms readback
#print axioms readback
end DeviceView
end Q1.Progress.Output.Dispatch
