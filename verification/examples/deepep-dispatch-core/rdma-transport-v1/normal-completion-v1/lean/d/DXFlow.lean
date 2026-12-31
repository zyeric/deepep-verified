import DPath

/-! Causal path through the actual receiver for every X word. The
device fetch and host event are both downstream of emit. No order
between those two reads is presumed. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.EventGraph CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2600000
variable {g : Graph}

namespace Capture
variable {p : Safe.Plan} (z : Capture g p) {r : R} (j : p.Event r)

theorem forward (f : F) (u : Use) :
    g.x.cause (z.ev j.1 r (.put j.2 f)) (z.ev j.1 r (.load j.2 u)) := by
  let t := z.joint j.1
  have localRun := Q.Tma.Edges.localRun
    ((t.flow.reduce (p.valid j.1) r _ _).mp (t.ready r))
  exact (localRun.run ((p.valid j.1).route r).sample.2.2).forward j.2 u f

theorem fetchAfter (f : F) :
    g.x.cause (z.ev j.1 r (.emit j.2 f)) (z.ev j.1 r (.fetch j.2 f)) :=
  (z.protocol j.1 r).deliver j.2 f

theorem received (w : XWord) :
    let ev := z.ev j.1 r
    g.x.cause (ev (.load j.2 (.x w))) (ev (.fill j.2 w)) ∧
    g.x.cause (ev (.fill j.2 w)) (ev (.pull j.2 w)) ∧
    g.x.cause (ev (.pull j.2 w)) (ev (.emit j.2 (.x w))) := by
  have rx := (z.protocol j.1 r).rx
  exact ⟨rx.land _ _,rx.ready _ _,rx.copy _ _⟩

theorem writtenAfter (f : F) (w : XWord) :
    g.x.cause (z.ev j.1 r (.put j.2 f)) (z.ev j.1 r (.emit j.2 (.x w))) := by
  obtain ⟨land,ready,copy⟩ := z.received j w
  exact g.ok.causeTrans (z.forward j f (.x w))
    (g.ok.causeTrans land (g.ok.causeTrans ready copy))

#assert_proof_axioms forward
#assert_proof_axioms received
#assert_proof_axioms writtenAfter
end Capture

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {z : DeviceView v n u g} {o : Observers z} {d : D} {x : Direct.Row v d n}
    {j : (z.plan d).Event x.r} {t : Clocks}

theorem DeviceView.Row.visible (row : z.Row o x j t) (cut : Cut v n) (f : F) :
    let cap := (z.port d).capture
    g.x.cause (cap.ev j.1 x.r (.emit j.2 f)) (DHost.sample (o.host d) x f) := by
  have walk := DLayout.aligned (u.bytes d) (z.controls d).layout cut.cold cut.done.complete
    (z.controls d).votes x.r
  have active := (DLayout.byRow_iff walk _ j).mpr row.result.positions.matched.2.2.2.2.symm
  have sync := ((o.ordered d).sync x f).cause g.ok
  rw [((z.port d).capture.locations (x := x) active f).2.1] at sync
  exact sync

theorem DeviceView.Row.afterPut (row : z.Row o x j t) (cut : Cut v n) (w : XWord) :
    let cap := (z.port d).capture
    g.x.cause (cap.ev j.1 x.r (.put j.2 (.x w))) (DHost.sample (o.host d) x (.x w)) :=
  g.ok.causeTrans ((z.port d).capture.writtenAfter j (.x w) w) (row.visible cut (.x w))

#assert_proof_axioms DeviceView.Row.afterPut
#print axioms DeviceView.Row.afterPut
end Q1.Progress.Output.Dispatch
