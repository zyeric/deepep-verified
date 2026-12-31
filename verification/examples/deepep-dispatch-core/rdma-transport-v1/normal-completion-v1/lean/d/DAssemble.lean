import DDevice
import DUnion

/-! A separated model for two destinations. The byte events can be
ordered before the receiver events as a whole, a sufficient construction
for the model's fragment, not physical scheduling evidence. Each Plane
is projected unchanged. For queue components with no observation on
nonreads, projection recovers the entire input execution by equality. -/
namespace Q1.Progress.Output.Dispatch.Reference
open CommVerify.DeepEP.Normal
open Chain (Channel Reader)
set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

inductive Component
  | ingress (d c s : D)
  | queue (d c : D) (r : Reader)

def level : Component → Nat
  | .ingress .. => 0
  | .queue .. => 1

variable {p : D → Safe.Plan}
abbrev Parts (p : D → Safe.Plan) :=
  ∀ d c, ((p d).chan c).Joint ((p d).valid c) c ((p d).packed c)

namespace Parts
variable (z : Parts p)

def family : Component → Graph
  | .ingress d c s =>
    let b := (z d c).flow.graph s
    ⟨_,_,b.p,b.x,b.consistent⟩
  | .queue d c r =>
    let q := z d c
    ⟨_,_,q.flow.actual ((p d).valid c) r (q.v r),q.e r,(q.ready r).ok⟩

abbrev graph := Union.graph (family z) level

def delivery (d c : D) : Delivery (graph z) ((p d).chan c) c ((p d).packed c) where
  clock := (z d c).flow.c
  timed := (z d c).flow.timed
  E := (z d c).flow.E
  plane := (z d c).flow.graph
  attached s := {
    image := Union.incl (family z) level (.ingress d c s)
    source := fun _ _ => rfl
    value := fun _ _ => rfl
    co := fun _ _ => Union.same (family z)
    cause := fun _ _ => Union.cause (family z) level }
  land := (z d c).flow.land
  look := (z d c).flow.look

def device (d c : D) (r : Reader) :
    Device (graph z) ((p d).valid c) (delivery z d c) r :=
  ⟨(z d c).v r,Union.incl (family z) level (.queue d c r)⟩

def Normalized := ∀ d c r e, Q.access e ≠ .read → ((z d c).e r).readsFrom e = e

variable {z}
theorem restrict (ok : Normalized z) (d c : D) (r : Reader) :
    (device z d c r).run = (z d c).e r :=
  Union.exactRun (family z) level (.queue d c r) (ok d c r)

theorem machine (ok : Normalized z) (d c : D) (r : Reader) : Machine (device z d c r) := by
  have edges := ((z d c).flow.reduce ((p d).valid c) r _ _).mp ((z d c).ready r)
  have eq := restrict ok d c r
  constructor <;> rw [eq]
  · exact edges.seen
  · exact edges.cache
  · exact edges.issued
  · exact edges.first
  · exact edges.step
  · exact edges.last
  · exact edges.reserve
  · exact edges.rx
  · exact edges.deliver
  · exact edges.staged
  · exact edges.result

def capture (ok : Normalized z) (d : D) : Capture (graph z) (p d) :=
  ⟨delivery z d,device z d,machine ok d⟩

theorem original (ok : Normalized z) (d c : D) :
    (capture ok d).joint c = z d c := by
  have ext {a : Channel} {h : a.Valid} {k} {m : a.Packing} (x y : a.Joint h k m)
      (f : x.flow = y.flow) (val : x.v = y.v) (e : x.e = y.e) : x = y := by
    cases x
    cases y
    simp only at f val e
    cases f
    cases val
    cases e
    rfl
  exact ext _ _ rfl rfl (funext (restrict ok d c))

theorem path (ok : Normalized z) (d c : D) (r : Reader) (s : D) (i : ((p d).chan c).T s)
    (b : Chain.ByteIx) (j : ((p d).q c r).I) (f : F) :
    (graph z).x.cause (((capture ok d).network c).take s r true i b)
      ((capture ok d).ev c r (.put j f)) :=
  .inl (by exact Nat.zero_lt_succ _)
end Parts


#assert_proof_axioms Parts.original
#assert_proof_axioms Parts.path
#print axioms Parts.original
end Q1.Progress.Output.Dispatch.Reference
