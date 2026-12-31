import W2PlusRails

/-! A graph-wide inclusion would require reflection of every old cause,
including paths from an ingress to a different queue. Instead reattach
each individual projection whose events have one constant rank. -/
namespace Q1.Progress.Output.Dispatch.W2.Rise
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO
open Chain (Channel)
set_option maxRecDepth 49152
set_option maxHeartbeats 3700000
variable {g : Graph} {p : Order g} (r : Trim p)
    {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {a : Channel} {c : D} {pack : a.Packing} {h : a.Valid}
    {t : Delivery g a c pack} {reader : R} {plan : Safe.Plan}

def Flat (p : Order g) (z : Image g P) :=
  ∀ i j, p.level (z.event i) = p.level (z.event j)

def image (z : Image g P) : Image r.graph P :=
  ⟨z.event,z.addr,z.inj,z.separate,z.typed,z.located,z.stores,z.init,fun h => .keep (z.ordered h),
   z.release,z.acquire,z.scope,z.cover⟩

theorem within (z : Image g P) (flat : Flat p z) (i j : E) :
    r.x.cause (z.event i) (z.event j) ↔ g.x.cause (z.event i) (z.event j) := by
  refine ⟨?_,Hull.keep⟩
  intro path
  rcases r.upper path with old|cross
  · exact old
  exact False.elim (Nat.ne_of_lt cross (flat i j))

theorem same (z : Image g P) (flat : Flat p z) :
    (image r z).localRun = z.localRun := by
  let w := image r z
  have rf : w.localRun.readsFrom = z.localRun.readsFrom := by
    funext i
    by_cases rd : P.access i = .read
    · exact z.inj ((w.actual rd).trans (z.actual rd).symm)
    simp only [Dispatch.Image.localRun,dite_eq_right rd]
  have order : w.localRun.cause = z.localRun.cause :=
    funext (fun i => funext (fun j => propext (within r z flat i j)))
  change Execution.mk w.localRun.readsFrom w.localRun.readValue
      w.localRun.coherence w.localRun.cause =
    Execution.mk z.localRun.readsFrom z.localRun.readValue
      z.localRun.coherence z.localRun.cause
  rw [rf,order]
  rfl

def attach (z : Attached g P X) (flat : Flat p z.image) : Attached r.graph P X :=
  ⟨image r z.image,z.source,z.value,z.co,
    fun i j => (within r z.image flat i j).trans (z.cause i j)⟩

def delivery (t : Delivery g a c pack) (flat : ∀ s, Flat p (t.attached s).image) :
    Delivery r.graph a c pack :=
  ⟨t.clock,t.timed,t.E,t.plane,fun s => attach r (t.attached s) (flat s),t.land,t.look⟩

variable (inPlane : ∀ s, Flat p (t.attached s).image)
def device (z : Device g h t reader) : Device r.graph h (delivery r t inPlane) reader :=
  ⟨z.values,image r z.place⟩

theorem run (z : Device g h t reader) (inQueue : Flat p z.place) :
    (device r inPlane z).run = z.run := same r z.place inQueue

theorem machine {z : Device g h t reader} (m : Machine z) (inQueue : Flat p z.place) :
    Machine (device r inPlane z) := by
  have eq := run r inPlane z inQueue
  constructor <;> rw [eq]
  · exact m.seen
  · exact m.cache
  · exact m.publish
  · exact m.first
  · exact m.step
  · exact m.last
  · exact m.reserve
  · exact m.rx
  · exact m.deliver
  · exact m.staged
  · exact m.compute

structure Separate (p : Order g) (z : Capture g plan) : Prop where
  ingress : ∀ c s, Flat p ((z.network c).attached s).image
  queue : ∀ c reader, Flat p (z.device c reader).place

def capture (z : Capture g plan) (test : Separate p z) : Capture r.graph plan where
  network c := delivery r (z.network c) (test.ingress c)
  device c k := device r (test.ingress c) (z.device c k)
  protocol c k := machine r (test.ingress c) (z.protocol c k) (test.queue c k)

theorem joint (z : Capture g plan) (test : Separate p z) (k : D) :
    (capture r z test).joint k = z.joint k :=
  DHost.Inclusion.joint_eq rfl rfl
    (funext (fun i => run r (test.ingress k) (z.device k i) (test.queue k i)))

#assert_proof_axioms within
#assert_proof_axioms same
#assert_proof_axioms run
#assert_proof_axioms machine
#assert_proof_axioms joint
#print axioms joint
end Q1.Progress.Output.Dispatch.W2.Rise
