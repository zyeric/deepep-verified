import DStale
import DHostCapture

/-! Rebuild the output map from the transported capture. Its addresses,
emit events, and fetch events agree everywhere with the lifted map.
Apply the graph-based host rule to that very capture, and exhibit a
failure on a capture of the same receiver run after one omission. -/
namespace Q1.Progress.Output.DHost
open CommVerify.DeepEP.Normal (F Q)
open CommVerify.DeepEP.Normal.Chain (Channel)
open CommVerify.DeepEP.Normal.Safe (Plan)
open _root_.Q1.Progress.Output.Dispatch (Graph Capture)
open Direct (Row Map)
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
    {g g' : Graph} {p : Plan}
    {ch : D → Channel} {a : Direct.Bytes B d} {h : DLayout.Channels B d ch}

def liftMap {E A E' A' : Type} (keep : E → E') (addr : A → A') (m : Map v d n E A) :
    Map v d n E' A' :=
  ⟨fun c => addr (m.addr c),fun c q => keep (m.write c q),fun x t => keep (m.read x t)⟩

theorem Inclusion.remap (u : Inclusion g g') (z : Capture g p) (addr : g.A → g'.A)
    (loc : ∀ c r (cell : Q.Cell),
      ((u.capture z).device c r).place.addr cell = addr ((z.device c r).place.addr cell))
    (v : Pair.Trace B) (n : Nat) (d : D) :
    (u.capture z).map v n d = liftMap u.keep addr (z.map v n d) := by
  unfold Dispatch.Capture.map liftMap
  congr 1
  · funext cell
    cases cell with
    | output r k f =>
      simp only [Dispatch.Capture.address]
      cases DLayout.byRow v n d r p k with
      | none => exact loc 0 0 .tail
      | some j => exact loc j.1 r (.output (p.row j) f)
    | _ => exact loc 0 0 .tail
  · funext cell q
    cases cell with
    | output r k f =>
      simp only [Dispatch.Capture.writer]
      cases DLayout.byRow v n d r p k with
      | none => exact u.ev z 0 0 (.prior .tail)
      | some j => exact u.ev z j.1 r (.emit j.2 f)
    | _ => exact u.ev z 0 0 (.prior .tail)
  · funext x stage
    cases stage with
    | output f =>
      simp only [Dispatch.Capture.reader]
      cases DLayout.byRow v n d x.r p (x.item.row B d x.r) with
      | none => exact u.ev z 0 0 (.prior .tail)
      | some j => exact u.ev z j.1 x.r (.fetch j.2 f)
    | _ => exact u.ev z 0 0 (.prior .tail)

namespace Append

theorem map_eq (z : Capture g p) (inv : Inventory g.p g.x (z.map v n d)) :
    (capture z inv).map v n d = mapping (z.map v n d) :=
  (inclusion g inv).remap z some (fun _ _ _ => rfl) v n d

theorem onMap (z : Capture g p) (inv : Inventory g.p g.x (z.map v n d)) :
    DHost.Reader (graph g inv).p (graph g inv).x ((capture z inv).map v n d) (host g.E) := by
  rw [map_eq z inv]
  exact readerAt (consistent inv)

theorem actual (z : Capture g (DLayout.plan a h))
    (aligned : ∀ r, Bridge.Aligned v n d (DLayout.plan a h) r)
    (x : Row v d n) (f : F) :
    let inv := z.inventory aligned
    let ext := capture z inv
    ext.execution = z.execution ∧
    sample (host g.E) x f ≠ (ext.map v n d).read x (.output f) ∧
    Seen (graph g inv).x (ext.map v n d) (host g.E) a x f := by
  have inv := z.inventory aligned
  refine ⟨sameExecution z inv,?_,Dispatch.Host.actual (capture z inv) aligned (onMap z inv) x f⟩
  rw [map_eq z inv]
  exact independent _ x f
end Append

namespace Gap
open _root_.Q1.Progress.Output.DHost.Append (host mapping)
variable {x : Row v d n} {f : F} {old : g.E}

theorem map_eq (off : Drop) (z : Capture g p) (inv : Inventory g.p g.x (z.map v n d))
    (alt : Alternative g.p (z.map v n d) x f old) :
    (capture off z inv alt).map v n d = mapping (z.map v n d) :=
  (inclusion g off inv alt).remap z some (fun _ _ _ => rfl) v n d

/-- A successful completion code and the correct device fetch coexist
with an older source at one host read. Bits can still coincide. -/
theorem failed (off : Drop) (z : Capture g (DLayout.plan a h))
    (aligned : ∀ r, Bridge.Aligned v n d (DLayout.plan a h) r)
    (x : Row v d n) (f : F) :
    let inv := z.inventory aligned
    ∃ (w : g.E) (alt : Alternative g.p (z.map v n d) x f w),
      let bad := graph g off inv alt
      let ext := capture off z inv alt
      let m := ext.map v n d
      ext.execution = z.execution ∧
      Cell bad.p m (host g.E) x f ∧ Covers bad.p bad.x m x f ∧
      bad.x.readValue (m.read x (.output f)) = a.value x f ∧
      bad.x.readsFrom (sample (host g.E) x f) ≠ m.writer x (.output f) ∧
      (bad.x.readValue (sample (host g.E) x f) = a.value x f ↔ g.p.writeValue w = a.value x f) ∧
      ¬ DHost.Reader bad.p bad.x m (host g.E) := by
  obtain ⟨w,alt⟩ := z.old aligned x f
  have inv := z.inventory aligned
  have bad := failure off inv alt
  refine ⟨w,alt,?_⟩
  dsimp only
  rw [map_eq off z inv alt]
  exact ⟨sameExecution off z inv alt,bad.aligned,bad.cover,
    (Dispatch.Host.fields z aligned x f).2.1,bad.wrong,
    ⟨fun e => bad.stale.symm.trans e,fun e => bad.stale.trans e⟩,
    fun read => bad.noEdge ((read.sync x f).cause bad.ok)⟩
end Gap

#assert_proof_axioms liftMap
#assert_proof_axioms Inclusion.remap
#assert_proof_axioms Append.map_eq
#assert_proof_axioms Append.onMap
#assert_proof_axioms Append.actual
#assert_proof_axioms Gap.map_eq
#assert_proof_axioms Gap.failed
#print axioms liftMap
#print axioms Inclusion.remap
#print axioms Append.map_eq
#print axioms Append.onMap
#print axioms Append.actual
#print axioms Gap.map_eq
#print axioms Gap.failed
end Q1.Progress.Output.DHost
