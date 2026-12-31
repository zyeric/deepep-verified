import DHostImage
import DDevice

/-! Transport the whole capture through an observation-preserving
embedding. The new host events neither replace the receiver execution
nor alter an ingress plane, its clock, or a receiver value function. -/
namespace Q1.Progress.Output.DHost
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal (F Q)
open CommVerify.DeepEP.Normal.Chain (Channel ByteIx)
open CommVerify.DeepEP.Normal.Safe (Plan)
open _root_.Q1.Progress.Output.Dispatch (Graph Image Attached Delivery Device Machine Capture)
open Direct (Row Map)
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

structure Inclusion (g g' : Graph) where
  keep : g.E → g'.E
  image : ∀ {E A : Type} {p : Program E A Nat}, Image g p → Image g' p
  event : ∀ {E A : Type} {p : Program E A Nat} (z : Image g p) i,
    (image z).event i = keep (z.event i)
  source : ∀ e, g'.x.readsFrom (keep e) = keep (g.x.readsFrom e)
  value : ∀ e, g'.x.readValue (keep e) = g.x.readValue e
  co : ∀ i j, g'.x.coherence (keep i) (keep j) ↔ g.x.coherence i j
  cause : ∀ i j, g'.x.cause (keep i) (keep j) ↔ g.x.cause i j

namespace Inclusion
variable {g g' : Graph} (u : Inclusion g g')
  {E A : Type} {p : Program E A Nat} {X : Execution E Nat}
  {a : Channel} {c : D} {pack : a.Packing} {h : a.Valid}
  {t : Delivery g a c pack} {r : R} {plan : Plan}

theorem localRun (z : Image g p) : (u.image z).localRun = z.localRun :=
  sameRun z (u.image z) u.keep (u.event z) u.source u.value u.co u.cause

def attach (z : Attached g p X) : Attached g' p X where
  image := u.image z.image
  source i rd := by rw [u.event,u.source,u.event,z.source i rd]
  value i rd := by rw [u.event,u.value,z.value i rd]
  co i j := by rw [u.event z.image i,u.event z.image j,u.co,z.co]
  cause i j := by rw [u.event z.image i,u.event z.image j,u.cause,z.cause]

def delivery (t : Delivery g a c pack) : Delivery g' a c pack :=
  ⟨t.clock,t.timed,t.E,t.plane,fun s => u.attach (t.attached s),t.land,t.look⟩

theorem ingress (t : Delivery g a c pack) (s : S) (r : R) (payload : Bool)
    (i : a.T s) (b : ByteIx) :
    (u.delivery t).put s i b = u.keep (t.put s i b) ∧
    (u.delivery t).take s r payload i b = u.keep (t.take s r payload i b) :=
  ⟨u.event (t.attached s).image _,u.event (t.attached s).image _⟩

def device (z : Device g h t r) : Device g' h (u.delivery t) r :=
  ⟨z.values,u.image z.place⟩

theorem run (z : Device g h t r) : (u.device z).run = z.run := u.localRun z.place

theorem machine {z : Device g h t r} (laws : Machine z) : Machine (u.device z) where
  seen k := by rw [u.run z]; exact laws.seen k
  cache := by rw [u.run z]; exact laws.cache
  publish k j f live := by rw [u.run z]; exact laws.publish k j f live
  first j b start := by rw [u.run z]; exact laws.first j b start
  step i j b next := by rw [u.run z]; exact laws.step i j b next
  last j b last := by rw [u.run z]; exact laws.last j b last
  reserve k f := by rw [u.run z]; exact laws.reserve k f
  rx := by rw [u.run z]; exact laws.rx
  deliver j f := by rw [u.run z]; exact laws.deliver j f
  staged j w := by rw [u.run z]; exact laws.staged j w
  compute j := by rw [u.run z]; exact laws.compute j

def capture (z : Capture g plan) : Capture g' plan where
  network k := u.delivery (z.network k)
  device k r := u.device (z.device k r)
  protocol k r := u.machine (z.protocol k r)

theorem joint_eq {z w : a.Joint h c pack} (flow : z.flow = w.flow) (values : z.v = w.v)
    (runs : z.e = w.e) : z = w := by
  cases z
  cases w
  dsimp only at flow values runs
  cases flow
  cases values
  cases runs
  rfl

theorem joint (z : Capture g plan) (k : D) : (u.capture z).joint k = z.joint k := by
  apply joint_eq
  · rfl
  · rfl
  · exact funext (fun r => u.run (z.device k r))

theorem execution (z : Capture g plan) : (u.capture z).execution = z.execution :=
  congrArg CommVerify.DeepEP.Normal.Safe.Execution.mk (funext (u.joint z))

theorem ev (z : Capture g plan) (k : D) (r : R) (e : Q.Ev (plan.q k r)) :
    (u.capture z).ev k r e = u.keep (z.ev k r e) :=
  u.event (z.device k r).place e
end Inclusion

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat} {g : Graph}
  {m : Map v d n g.E g.A} {plan : Plan}

namespace Append

noncomputable def inclusion (g : Graph) {m : Map v d n g.E g.A}
    (inv : Inventory g.p g.x m) : Inclusion g (graph g inv) where
  keep := Node.keep
  image z := Append.image z inv
  event _ _ := rfl
  source _ := rfl
  value _ := rfl
  co _ _ := Iff.rfl
  cause _ _ := Iff.rfl

noncomputable def capture (z : Capture g plan) (inv : Inventory g.p g.x m) :
    Capture (graph g inv) plan :=
  (inclusion g inv).capture z

theorem sameExecution (z : Capture g plan) (inv : Inventory g.p g.x m) :
    (capture z inv).execution = z.execution :=
  (inclusion g inv).execution z

theorem sameEvent (z : Capture g plan) (inv : Inventory g.p g.x m)
    (c : D) (r : R) (e : Q.Ev (plan.q c r)) :
    (capture z inv).ev c r e = Node.keep (z.ev c r e) :=
  (inclusion g inv).ev z c r e
end Append

namespace Gap
open _root_.Q1.Progress.Output.DHost.Append (Node)
variable {x : Row v d n} {f : F} {old : g.E}

noncomputable def inclusion (g : Graph) (off : Drop) {m : Map v d n g.E g.A}
    {x : Row v d n} {f : F} {old : g.E}
    (inv : Inventory g.p g.x m) (alt : Alternative g.p m x f old) :
    Inclusion g (graph g off inv alt) where
  keep := Node.keep
  image z := Gap.image off z inv alt
  event _ _ := rfl
  source _ := rfl
  value _ := rfl
  co _ _ := Iff.rfl
  cause _ _ := ⟨And.left,fun e => ⟨e,Iff.rfl⟩⟩

noncomputable def capture (off : Drop) (z : Capture g plan) (inv : Inventory g.p g.x m)
    (alt : Alternative g.p m x f old) : Capture (graph g off inv alt) plan :=
  (inclusion g off inv alt).capture z

theorem sameExecution (off : Drop) (z : Capture g plan) (inv : Inventory g.p g.x m)
    (alt : Alternative g.p m x f old) :
    (capture off z inv alt).execution = z.execution :=
  (inclusion g off inv alt).execution z

theorem sameEvent (off : Drop) (z : Capture g plan) (inv : Inventory g.p g.x m)
    (alt : Alternative g.p m x f old) (c : D) (r : R) (e : Q.Ev (plan.q c r)) :
    (capture off z inv alt).ev c r e = Node.keep (z.ev c r e) :=
  (inclusion g off inv alt).ev z c r e

theorem sameDevice (off : Drop) (z : Capture g plan) (inv : Inventory g.p g.x m)
    (alt : Alternative g.p m x f old) :
    (capture off z inv alt).execution = (Append.capture z inv).execution :=
  (sameExecution off z inv alt).trans (Append.sameExecution z inv).symm
end Gap

#assert_proof_axioms Inclusion.localRun
#assert_proof_axioms Inclusion.attach
#assert_proof_axioms Inclusion.delivery
#assert_proof_axioms Inclusion.ingress
#assert_proof_axioms Inclusion.device
#assert_proof_axioms Inclusion.run
#assert_proof_axioms Inclusion.machine
#assert_proof_axioms Inclusion.capture
#assert_proof_axioms Inclusion.joint_eq
#assert_proof_axioms Inclusion.joint
#assert_proof_axioms Inclusion.execution
#assert_proof_axioms Inclusion.ev
#assert_proof_axioms Append.inclusion
#assert_proof_axioms Append.capture
#assert_proof_axioms Append.sameExecution
#assert_proof_axioms Append.sameEvent
#assert_proof_axioms Gap.inclusion
#assert_proof_axioms Gap.capture
#assert_proof_axioms Gap.sameExecution
#assert_proof_axioms Gap.sameEvent
#assert_proof_axioms Gap.sameDevice
#print axioms Inclusion.localRun
#print axioms Inclusion.attach
#print axioms Inclusion.delivery
#print axioms Inclusion.ingress
#print axioms Inclusion.device
#print axioms Inclusion.run
#print axioms Inclusion.machine
#print axioms Inclusion.capture
#print axioms Inclusion.joint_eq
#print axioms Inclusion.joint
#print axioms Inclusion.execution
#print axioms Inclusion.ev
#print axioms Append.inclusion
#print axioms Append.capture
#print axioms Append.sameExecution
#print axioms Append.sameEvent
#print axioms Gap.inclusion
#print axioms Gap.capture
#print axioms Gap.sameExecution
#print axioms Gap.sameEvent
#print axioms Gap.sameDevice
end Q1.Progress.Output.DHost
