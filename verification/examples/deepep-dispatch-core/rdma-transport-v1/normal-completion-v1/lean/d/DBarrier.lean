import DTwoHosts

/-! A wrong value, not only a different RF edge. Keep the complete
device (both domains) and choose the initialization of one output
field after omitting one host-ordering requirement. The completion
read still sees the unique signal and the success code. -/
namespace Q1.Progress.Output.Dispatch.DeviceView
open CommVerify.DeepEP.Normal
open DHost.Gap (Alternative Failure Drop)
open DHost.Append (host)
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
  {g : Graph} {d : D}
  (cut : Cut v n) (z : DeviceView v n u g)

def Hazard (x : Direct.Row v d n) (f : F) (old : Nat) (off : Drop) :=
  let src := (z.port d).capture
  let m := src.map v n d
  let inv := inventory cut z d
  ∃ w, ∃ alt : Alternative g.p m x f w,
    let bad := DHost.Gap.graph g off inv alt
    let carried := z.move (DHost.Gap.inclusion g off inv alt)
    let output := (carried.port d).capture.map v n d
    Failure off g.p g.x m x f w ∧ (∀ k, carried.runs k = z.runs k) ∧
      DHost.Cell bad.p output (host g.E) x f ∧
      DHost.Covers bad.p bad.x output x f ∧
      bad.x.readValue (output.read x (.output f)) = (u.bytes d).value x f ∧
      bad.x.readValue (DHost.sample (host g.E) x f) = old ∧
      bad.x.readValue (DHost.sample (host g.E) x f) ≠ (u.bytes d).value x f ∧
      ¬ DHost.Reader bad.p bad.x output (host g.E)

theorem weakened (x : Direct.Row v d n) (f : F) (old : Nat)
    (zero : ∀ c k, ((z.port d).capture.device c x.r).values.initial (.output k f) = old)
    (diff : old ≠ (u.bytes d).value x f) (off : Drop) : Hazard cut z x f old off := by
  let y := (z.port d).capture
  have aligned := DLayout.aligned (u.bytes d) (z.controls d).layout cut.cold
    cut.done.complete (z.controls d).votes
  obtain ⟨j,_,active⟩ := Capture.locate aligned x
  obtain ⟨addr,wr,_⟩ := y.locations (x := x) active f
  let a := (y.device j.1 x.r).place
  let evt := Q.Ev.prior (q := (z.plan d).q j.1 x.r) (.output ((z.plan d).row j) f)
  let w := a.event evt
  have alt : Alternative g.p (y.map v n d) x f w := by
    refine ⟨a.writer (w := evt) rfl,(a.located evt).trans addr.symm,?_⟩
    intro eq
    have same := a.inj (b := .emit j.2 f) (eq.trans wr)
    contradiction
  have initial : g.p.writeValue w = old := (a.stores evt rfl).trans (zero j.1 _)
  let inv := inventory cut z d
  have bad := DHost.Gap.failure off inv alt
  have seen := bad.stale.trans initial
  refine ⟨w,alt,bad,fun k => z.same (DHost.Gap.inclusion g off inv alt) k,?_⟩
  have eq := DHost.Gap.map_eq off y inv alt
  let aGraph := DHost.Gap.graph g off inv alt
  let m := (DHost.Gap.capture off y inv alt).map v n d
  change DHost.Cell aGraph.p m (host g.E) x f ∧ DHost.Covers aGraph.p aGraph.x m x f ∧
    aGraph.x.readValue (m.read x (.output f)) = (u.bytes d).value x f ∧
    aGraph.x.readValue (DHost.sample (host g.E) x f) = old ∧
    aGraph.x.readValue (DHost.sample (host g.E) x f) ≠ (u.bytes d).value x f ∧
    ¬ DHost.Reader aGraph.p aGraph.x m (host g.E)
  unfold m
  rw [eq]
  exact ⟨bad.aligned,bad.cover,(Host.fields y aligned x f).2.1,seen,
    fun wrong => diff (seen.symm.trans wrong),
    fun reader => bad.noEdge ((reader.sync x f).cause bad.ok)⟩

#assert_proof_axioms weakened
#print axioms weakened
end Q1.Progress.Output.Dispatch.DeviceView
