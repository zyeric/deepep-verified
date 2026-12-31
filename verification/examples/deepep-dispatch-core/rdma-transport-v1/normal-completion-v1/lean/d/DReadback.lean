import DOutput
import DLayoutRows
import DHostAppend

/-! Join the host detector and the actual receiver graph using the
run-indexed inverse table, which reconstructs a *merged* queue coordinate.
Only .output is exposed. Inactive addresses and all other stages are
sent to an unused default. No Direct.Binding for them is asserted. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {g : Graph}
    {ch : D → Chain.Channel} {a : Direct.Bytes B d} {h : DLayout.Channels B d ch}

namespace Capture
variable {p : Safe.Plan} (z : Capture g p)

def address (v : Pair.Trace B) (n : Nat) (d : D) : Direct.Cell → g.A
  | .output r k f =>
    match DLayout.byRow v n d r p k with
    | some j => z.out j f
    | none => (z.device 0 0).place.addr .tail
  | _ => (z.device 0 0).place.addr .tail

def writer (v : Pair.Trace B) (n : Nat) (d : D) : Direct.Cell → Nat → g.E
  | .output r k f, _ =>
    match DLayout.byRow v n d r p k with
    | some j => z.ev j.1 r (.emit j.2 f)
    | none => z.ev 0 0 (.prior .tail)
  | _, _ => z.ev 0 0 (.prior .tail)

def reader (x : Direct.Row v d n) : Direct.Stage → g.E
  | .output f =>
    match DLayout.byRow v n d x.r p (x.item.row B d x.r) with
    | some j => z.ev j.1 x.r (.fetch j.2 f)
    | none => z.ev 0 0 (.prior .tail)
  | _ => z.ev 0 0 (.prior .tail)

def map (v : Pair.Trace B) (n : Nat) (d : D) : Direct.Map v d n g.E g.A :=
  ⟨z.address v n d,z.writer v n d,z.reader⟩

theorem locations {x : Direct.Row v d n} {j : p.Event x.r}
    (same : DLayout.byRow v n d x.r p (x.item.row B d x.r) = some j) (f : F) :
    (z.map v n d).addr (Direct.cell x (.output f)) = z.out j f ∧
    (z.map v n d).writer x (.output f) = z.ev j.1 x.r (.emit j.2 f) ∧
    (z.map v n d).read x (.output f) = z.ev j.1 x.r (.fetch j.2 f) := by
  simp only [map,Direct.Map.writer,Direct.cell,Direct.ticket,address,writer,reader,same,
    and_self]

variable (aligned : ∀ r, Bridge.Aligned v n d p r)
include aligned

theorem locate (x : Direct.Row v d n) :
    ∃ j : p.Event x.r, DLayout.RowLink v n d x.r p x.item j ∧
      DLayout.byRow v n d x.r p (x.item.row B d x.r) = some j := by
  obtain ⟨j,link,_⟩ := DLayout.fromItem (aligned x.r) x.actual
  exact ⟨j,link,(DLayout.byRow_iff (aligned x.r) _ _).mpr link.matched.2.2.2.2.symm⟩

theorem inventory : DHost.Inventory g.p g.x (z.map v n d) := by
  refine ⟨g.ok,?_,?_,?_⟩
  · intro x f
    obtain ⟨j,_,eq⟩ := locate aligned x
    rw [(z.locations (x := x) eq f).2.1]
    exact (z.emit j f).1
  · intro x f
    obtain ⟨j,_,eq⟩ := locate aligned x
    obtain ⟨address,store,_⟩ := z.locations (x := x) eq f
    rw [address,store]
    exact (z.emit j f).2.1
  · intro x f w wr loc
    obtain ⟨j,_,eq⟩ := locate aligned x
    obtain ⟨address,store,_⟩ := z.locations (x := x) eq f
    rw [store]
    exact z.latest j f w wr (loc.trans address)

end Capture

namespace Host
variable (z : Capture g (DLayout.plan a h))
    (aligned : ∀ r, Bridge.Aligned v n d (DLayout.plan a h) r)
include aligned

theorem fields (x : Direct.Row v d n) (f : F) :
    g.x.readsFrom ((z.map v n d).read x (.output f)) = (z.map v n d).writer x (.output f) ∧
    g.x.readValue ((z.map v n d).read x (.output f)) = a.value x f ∧
    g.p.writeValue ((z.map v n d).writer x (.output f)) = a.value x f := by
  obtain ⟨j,link,eq⟩ := Capture.locate aligned x
  obtain ⟨_,store,read⟩ := z.locations (x := x) eq f
  rw [store,read]
  have key := link.matched.2.2.2.1
  have answer : Q.spec ((DLayout.plan a h).input x.r)
      ((DLayout.plan a h).key j).1 ((DLayout.plan a h).key j).2 f = a.value x f := by
    rw [← key]
    rfl
  exact ⟨(z.fetch j f).1,(z.fetch j f).2.trans answer,(z.written j f).trans answer⟩

theorem actual {host : DHost.Host g.E} (obs : DHost.Reader g.p g.x (z.map v n d) host)
    (x : Direct.Row v d n) (f : F) : DHost.Seen g.x (z.map v n d) host a x f := by
  have read := DHost.current g.ok (obs.cell x f) ((obs.sync x f).cause g.ok)
    ((z.inventory aligned).cover x f)
  have ok := fields z aligned x f
  exact ⟨read.source,(read.value.trans ok.2.2).trans ok.2.1.symm,read.value.trans ok.2.2⟩

open DHost.Append in
theorem appended (x : Direct.Row v d n) (f : F) :
    let m := z.map v n d
    DHost.Seen (execution g.p g.x m) (mapping m) (host g.E) a x f := by
  have read := DHost.Append.read (z.inventory aligned) x f
  obtain ⟨_,fetch,emit⟩ := fields z aligned x f
  have eq : (execution g.p g.x (z.map v n d)).readValue (DHost.sample (host g.E) x f) =
      a.value x f := read.value.trans emit
  exact ⟨read.source,eq.trans fetch.symm,eq⟩

#assert_proof_axioms fields
#assert_proof_axioms actual
#assert_proof_axioms appended
#print axioms actual
#print axioms appended
end Host
#assert_proof_axioms Capture.inventory
end Q1.Progress.Output.Dispatch
