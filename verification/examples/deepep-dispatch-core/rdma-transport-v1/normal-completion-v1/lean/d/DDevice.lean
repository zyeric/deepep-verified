import DRestrict
import ParamSafe

/-! A single graph is fixed before the source, reader or word is chosen.
The ingress maps the byte plane observations (even if the observed
writer is wrong). The receiver execution is a restriction, without a
local consistency, RF, fetch-value or Ready hypothesis. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.EventGraph CommVerify.DeepEP.Normal
open Chain (Channel Reader)
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

structure Attached (g : Graph) {E A : Type} (p : Program E A Nat) (x : Execution E Nat) where
  image : Image g p
  source : ∀ i, p.access i = .read →
    g.x.readsFrom (image.event i) = image.event (x.readsFrom i)
  value : ∀ i, p.access i = .read → g.x.readValue (image.event i) = x.readValue i
  co : ∀ i j, g.x.coherence (image.event i) (image.event j) ↔ x.coherence i j
  cause : ∀ i j, g.x.cause (image.event i) (image.event j) ↔ x.cause i j

structure Delivery (g : Graph) (a : Channel) (ch : D) (p : a.Packing) where
  clock : a.Clock
  timed : ∀ r, clock.Timed ch r
  E : D → Type
  plane : ∀ s, a.Plane s (E s)
  attached : ∀ s, Attached g (plane s).p (plane s).x
  land : ∀ s, (plane s).Land ch (p.value s)
  look : ∀ s, (plane s).Look clock

variable {g : Graph} {a : Channel} {ch : D} {p : a.Packing}

def Delivery.flow (t : Delivery g a ch p) : a.Flow ch p :=
  ⟨t.clock,t.timed,t.E,t.plane,t.land,t.look⟩

def Delivery.put (t : Delivery g a ch p) (s : D) (i : a.T s) (b : Chain.ByteIx) :=
  (t.attached s).image.event ((t.plane s).put i b)

def Delivery.take (t : Delivery g a ch p) (s : D) (r : Reader) (payload : Bool)
    (i : a.T s) (b : Chain.ByteIx) :=
  (t.attached s).image.event ((t.plane s).take r payload i b)

theorem Delivery.bytes (t : Delivery g a ch p) (h : a.Valid)
    (s : D) (r : Reader) (payload : Bool) (i : a.T s) (b : Chain.ByteIx)
    (used : a.needed r s i b payload) :
    g.x.readsFrom (t.take s r payload i b) = t.put s i b ∧
    g.x.readValue (t.take s r payload i b) = p.value s i b := by
  have read := ((t.look s).read r payload i b used).reader
  have actual := (t.look s).source (t.land s) h r (t.timed r) payload i b used
  exact ⟨((t.attached s).source _ read).trans (congrArg _ actual.1),
    ((t.attached s).value _ read).trans actual.2⟩

/-- A receiver event map with actual operation semantics. In particular
the put action uses the measured ingress bytes via Flow.actual. -/
structure Device (g : Graph) (h : a.Valid) (t : Delivery g a ch p) (r : Reader) where
  values : Q.Values (a.queue r)
  place : Image g (t.flow.actual h r values)

noncomputable abbrev Device.run {h : a.Valid} {t : Delivery g a ch p} {r : Reader}
    (z : Device g h t r) := z.place.localRun

/-- Control samples, protocol edges and arithmetic on the actual reads.
Receiver is the original 1536-byte trace and byte-to-word issue mapping. -/
structure Machine {h : a.Valid} {t : Delivery g a ch p} {r : Reader}
    (z : Device g h t r) : Prop where
  seen : ∀ k, z.run.readValue (.see k) = k.val
  cache : (a.path r).out.credit.Matches z.run
  publish : ∀ k j f, (a.queue r).contains k j → z.run.cause (.put j f) (.post k)
  first : ∀ j : (a.queue r).I, ∀ u, (j.val=0 ∨ (a.queue r).stop (j.val-1)=j.val) →
    z.run.cause (.see ((Q.Record.valid (h.route r).sample.1).endpoint j)) (.load j u)
  step : ∀ i j : (a.queue r).I, ∀ u, i.val+1=j.val → z.run.cause (.load i u) (.load j u)
  last : ∀ j : (a.queue r).I, ∀ u, j.val+1=(a.queue r).batch j →
    z.run.cause (.load j u) (.pay ((Q.Record.valid (h.route r).sample.1).endpoint j))
  reserve : ∀ k : (a.queue r).Wrap, ∀ f, z.run.cause (.poll k) (.put k.val f)
  rx : Q.Tma.Receiver z.run
  deliver : ∀ j f, z.run.cause (.emit j f) (.fetch j f)
  staged : ∀ j w, z.values.staged j w = z.run.readValue (.load j (.x w))
  compute : ∀ j, z.values.result j = Q.compute (p.input r)
    (fun u => z.run.readValue (.load j u)) (fun w => z.run.readValue (.pull j w))

theorem Machine.ready {h : a.Valid} {t : Delivery g a ch p} {r : Reader}
    {z : Device g h t r} (u : Machine z) : t.flow.Ready h r z.values z.run :=
  ⟨z.place.consistent,u.seen,u.cache,
    (t.clock.publish ch r (t.timed r) (Q.Record.valid (h.route r).sample.1) z.run).mpr u.publish,
    u.first,u.step,u.last,u.reserve,u.rx,u.deliver,u.staged,u.compute⟩

structure Capture (g : Graph) (a : Safe.Plan) where
  network : ∀ c, Delivery g (a.chan c) c (a.packed c)
  device : ∀ c r, Device g (a.valid c) (network c) r
  protocol : ∀ c r, Machine (device c r)

variable {plan : Safe.Plan}
noncomputable def Capture.joint (z : Capture g plan) (c : D) :
    (plan.chan c).Joint (plan.valid c) c (plan.packed c) where
  flow := (z.network c).flow
  v r := (z.device c r).values
  e r := (z.device c r).run
  ready r := (z.protocol c r).ready

noncomputable def Capture.execution (z : Capture g plan) : Safe.Execution plan := ⟨z.joint⟩

theorem Capture.safe (z : Capture g plan) : Safe.Correct z.execution := Safe.safety z.execution

def Capture.ev (z : Capture g plan) (c : D) (r : Reader) :=
  (z.device c r).place.event

theorem Capture.fetch (z : Capture g plan) {r : Reader} (j : plan.Event r) (f : F) :
    g.x.readsFrom (z.ev j.1 r (.fetch j.2 f)) = z.ev j.1 r (.emit j.2 f) ∧
    g.x.readValue (z.ev j.1 r (.fetch j.2 f)) =
      Q.spec (plan.input r) (plan.key j).1 (plan.key j).2 f := by
  have h := (z.safe.output j.1 r j.2).2.2.2 f
  exact ⟨(z.device j.1 r).place.fromLocal (r := .fetch j.2 f) rfl h.1,h.2⟩

#assert_proof_axioms Delivery.bytes
#assert_proof_axioms Machine.ready
#assert_proof_axioms Capture.execution
#assert_proof_axioms Capture.safe
#assert_proof_axioms Capture.fetch
#print axioms Capture.execution
#print axioms Capture.fetch
end Q1.Progress.Output.Dispatch
