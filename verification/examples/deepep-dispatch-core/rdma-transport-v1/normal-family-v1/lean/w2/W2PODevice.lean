import W2POThinProvider
import DInterpose
import DOneGraph

/-! An arbitrary subset of the upper cross-component order which
covers the required operands. Rebuild the two original projections
on the smaller X, then add only the field PO of Overlay.input. -/
namespace Q1.Progress.Output.Dispatch.W2PO.Device
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 4300000
variable {g a : Graph} (b : Boundary g) (r : Trim (b.order a))

theorem internal {i} {x y : (Collate.pair g a i).E} :
    r.x.cause ⟨i,x⟩ ⟨i,y⟩ ↔ (Collate.pair g a i).x.cause x y :=
  ⟨fun h => (b.internal a).mp (r.upper h),fun h => .keep (.inr (.both h))⟩

def embed : DHost.Inclusion g r.graph where
  keep := Collate.device g a
  image m :=
    let t := (Collate.embed g a).image m
    { event := t.event
      addr := t.addr
      inj := t.inj
      separate := t.separate
      typed := t.typed
      located := t.located
      stores := t.stores
      init := t.init
      ordered h := .keep (t.ordered h)
      release := t.release
      acquire := t.acquire
      scope := t.scope
      cover := t.cover }
  event _ _ := rfl
  source _ := rfl
  value _ := rfl
  co := (Collate.embed g a).co
  cause i j := internal b r (i := false) (x := i) (y := j)

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {z : DeviceView v n u g}

theorem output (z : DeviceView v n u g) (d : D) :
    Stack.output (z.move (embed b r)) d = Stack.output (b.inserted a z) d := by
  rw [b.output a z d]
  exact (embed b r).remap (z.port d).capture
    (fun addr : g.A => (⟨false,addr⟩ : Union.A (Collate.pair g a))) (fun _ _ _ => rfl) v n d

def observe (o : Observers z) : Observers (z.move (embed b r)) where
  host := (b.observing a o).host
  ordered := by
    intro d
    change DHost.Reader _ _ (Stack.output (z.move (embed b r)) d) _
    rw [output]
    have old := (b.observing a o).ordered d
    exact ⟨old.cell,fun x f => r.link (old.sync x f)⟩
  distinct := by
    intro d x f
    change _ ≠ (Stack.output (z.move (embed b r)) d).read x (.output f)
    rw [output]
    exact (b.observing a o).distinct d x f

theorem keepUnique {d} (h : Live.Unique z d) : Live.Unique (z.move (embed b r)) d := by
  unfold Live.Unique
  rw [output]
  exact b.unique a h

theorem keepApart (z : DeviceView v n u g) {d} (m : Direct.Map v d n a.E a.A) :
    Live.Apart (z.move (embed b r)) d (Union.mapping (Collate.pair g a) true m) := by
  unfold Live.Apart
  rw [output]
  exact b.apart a z m

theorem need {m : ∀ d, Direct.Map v d n a.E a.A}
    (h : Need (b.inserted a z) (Collate.maps g a m) r.x.cause) :
    Overlay.Before (z.move (embed b r)) (Collate.maps g a m) := by
  intro d x t f used
  rw [output]
  exact h d x t f used

variable {plans : Consumer.Both v n u}
def placement (base : InPlace plans g) (size : Consumer.Rings plans) : InPlace plans r.graph where
  received d := (embed b r).capture (base.received d)
  anchored := base.anchored
  visible d := (((base.view size).move (embed b r)).port d).timing.link

theorem run (base : InPlace plans g) (size : Consumer.Rings plans) (d : D) :
    (placement b r base size).run d = base.run d := by
  apply Reattach.ext
  intro c
  have one := ((placement b r base size).exactRun size d c).1
  have two := (base.exactRun size d c).1
  have agree := (base.view size).same (embed b r) d
  exact eq_of_heq (one.trans ((heq_of_eq (congrArg (fun x => x.run c) agree)).trans two.symm))

#assert_proof_axioms internal
#assert_proof_axioms embed
#assert_proof_axioms output
#assert_proof_axioms observe
#assert_proof_axioms keepUnique
#assert_proof_axioms keepApart
#assert_proof_axioms need
#assert_proof_axioms placement
#assert_proof_axioms run
#print axioms observe
#print axioms run
end Q1.Progress.Output.Dispatch.W2PO.Device
