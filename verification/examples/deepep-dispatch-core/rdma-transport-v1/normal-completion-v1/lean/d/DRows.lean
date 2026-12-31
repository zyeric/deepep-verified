import DData
import DControl
import DReadback
import DLayoutInput

/-! A consumer at a caller-specified cut. Layout and input are computed,
all observations and the clock projection belong to one given graph.
The ordering premise is stated on actual events. No field value, RF,
correctness theorem or preselected Safe.Execution is a hypothesis. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2100000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
  {g : Graph} {a : Direct.Bytes B d} {ch : D → Chain.Channel} {h : Ledger v n d ch}

structure Scheduled (v : Pair.Trace B) (n : Nat) (d : D) {p : Safe.Plan}
    (z : Capture g p) : Prop where
  clocks : ∀ {r e x} {j : p.Event r}, Line v d r n e x → Bridge.Matches B d e p r j →
    let t := (z.network j.1).clock
    (∀ b, x.copy ≤ t.atHit r j.2 b ∧ t.atHit r j.2 b ≤ x.wait) ∧
    x.copy ≤ t.last r j.2 ∧ t.last r j.2 ≤ x.wait ∧ t.done r j.2 = x.wait
  link : ∀ {r} (j : p.Event r) b f,
    g.x.cause (z.ingress j b) (z.ev j.1 r (.put j.2 f))

/-- Local to one domain. Handoff to two domains requires the *same*
input and graph. The field values are never nominated by the client. -/
structure PortView (g : Graph) (a : Direct.Bytes B d) (h : Ledger v n d ch) where
  capture : Capture g (DLayout.plan a h.layout)
  timing : Scheduled v n d capture

namespace PortView
variable (z : PortView g a h)

structure Evidence (z : PortView g a h) (x : Direct.Row v d n)
    (j : (DLayout.plan a h.layout).Event x.r) (t : Clocks) : Prop where
  positions : DLayout.RowLink v n d x.r (DLayout.plan a h.layout) x.item j
  controls : Timetable v n d ch x.r x.item t
  service : ∀ b, let tm := (z.capture.network j.1).clock
    t.copy ≤ tm.atHit x.r j.2 b ∧ tm.atHit x.r j.2 b ≤ t.wait
  completed : (z.capture.network j.1).clock.done x.r j.2 = t.wait
  data : Capture.Data z.capture x j
  causal : ∀ b f, g.x.cause (z.capture.ingress j b) (z.capture.ev j.1 x.r (.put j.2 f))

theorem evidence {x : Direct.Row v d n}
    {j : (DLayout.plan a h.layout).Event x.r} {t : Clocks}
    (m : DLayout.RowLink v n d x.r (DLayout.plan a h.layout) x.item j)
    (l : Line v d x.r n x.item t) : Evidence z x j t := by
  have edge := z.timing.clocks l m.matched
  exact ⟨m,h.times l,edge.1,edge.2.2.2,z.capture.data x m.matched,z.timing.link j⟩

variable (cold : v.state 0 = Pair.initial B) (done : Done v n)
include cold done

theorem each (x : Direct.Row v d n) :
    ∃ j t, Evidence z x j t ∧ ∀ k u, Evidence z x k u → k = j ∧ u = t := by
  obtain ⟨j,m,one⟩ := DLayout.fromItem (DLayout.aligned a h.layout cold done h.votes x.r) x.actual
  obtain ⟨t,l⟩ := line cold x.actual
  exact ⟨j,t,z.evidence m l,fun k _ other => ⟨one k other.positions,other.controls.line.unique l⟩⟩

theorem events (r : R) (j : (DLayout.plan a h.layout).Event r) :
    ∃ e, ∃ u : Actual v d r n e, ∃ t, Evidence z ⟨r,e,u⟩ j t ∧
      ∀ f, ∀ w : Actual v d r n f, ∀ s, Evidence z ⟨r,f,w⟩ j s → f = e ∧ s = t := by
  obtain ⟨e,m,one⟩ := DLayout.fromEvent (DLayout.aligned a h.layout cold done h.votes r) j
  obtain ⟨t,l⟩ := line cold m.actual
  refine ⟨e,m.actual,t,z.evidence m l,?_⟩
  intro f w s other
  have eq := one f other.positions
  subst f
  exact ⟨rfl,other.controls.line.unique l⟩

theorem host {host : DHost.Host g.E}
    (barrier : DHost.Reader g.p g.x (z.capture.map v n d) host)
    (x : Direct.Row v d n) (f : F) :
    DHost.Seen g.x (z.capture.map v n d) host a x f :=
  Host.actual z.capture (DLayout.aligned a h.layout cold done h.votes) barrier x f

theorem finished :
    Safe.Correct z.capture.execution ∧
    (∀ r, DLayout.Index v n d r (DLayout.plan a h.layout)) ∧
    DHost.Inventory g.p g.x (z.capture.map v n d) :=
  ⟨z.capture.safe,fun r => DLayout.index (DLayout.aligned a h.layout cold done h.votes r),
    z.capture.inventory (DLayout.aligned a h.layout cold done h.votes)⟩

#assert_proof_axioms evidence
#assert_proof_axioms each
#assert_proof_axioms events
#assert_proof_axioms host
#assert_proof_axioms finished
#print axioms each
#print axioms events
#print axioms host
end PortView

structure DeviceView (v : Pair.Trace B) (n : Nat) (u : DLayout.SharedInput B)
    (g : Graph) where
  ch : D → D → Chain.Channel
  controls : ∀ d, Ledger v n d (ch d)
  port : ∀ d, PortView g (u.bytes d) (controls d)

namespace DeviceView
variable {u : DLayout.SharedInput B} (z : DeviceView v n u g)
abbrev plan (d : D) := DLayout.plan (u.bytes d) (z.controls d).layout

noncomputable def runs (d : D) : Safe.Execution (z.plan d) := (z.port d).capture.execution

end DeviceView
end Q1.Progress.Output.Dispatch
