import DStage
import DAccess
import DTerminal

/-! A host observation evaluated from the *actual* staged reads of the
same original row, on one supplied graph. Both formulations of the
handoff (forwarder read vs whole-cell read) follow from the observations. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2900000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {o : Observers z} {tr : Streams v}
    {m : ∀ d, Direct.Map v d n g.E g.A} {d : D}

structure Through (z : DeviceView v n u g) (o : Observers z)
    (m : Direct.Map v d n g.E g.A) (x : Direct.Row v d n)
    (j : (z.plan d).Event x.r) (w : Clocks) (t : Nat) (fill pull : F → g.E) : Prop where
  row : z.Row o x j w
  batch : Release v n d x.r x.item w (((z.plan d).q j.1 x.r).stop j.2.val) t
  unique : ∀ k, Release v n d x.r x.item w (((z.plan d).q j.1 x.r).stop j.2.val) k → k = t
  compares : Compare.Agreement (z.port d) g.x m x j w
  stages : Passage (z.port d) x j w fill pull
  fromPrivate : ∀ f, g.x.readsFrom (DHost.sample (o.host d) x f) =
      (z.port d).capture.ev j.1 x.r (.emit j.2 f) ∧
    g.x.readValue (DHost.sample (o.host d) x f) = Q.compute ((u.bytes d).input x.r)
      (fun a => g.x.readValue (pull a.field)) (fun y => g.x.readValue (pull (.x y))) f
  fromOutput : ∀ f, g.x.readValue (DHost.sample (o.host d) x f) =
    g.x.readValue (m.read x (.output f))

theorem Stack.Joined.through (joined : Stack.Joined z o tr g.p g.x m)
    (x : Direct.Row v d n) {fill pull : F → g.E}
    (stored : ∀ f, g.x.readsFrom (pull f) = fill f ∧ g.x.readValue (pull f) = (u.bytes d).wire x f) :
    ∃ j w t, Through z o (m d) x j w t fill pull := by
  obtain ⟨j,w,t,row,compare,fields,batch,unique⟩ := joined.atRow x
  have path := passage row.result stored
  refine ⟨j,w,t,row,batch,unique,compare,path,?_,fields⟩
  intro f
  have cut := joined.result.cut
  have walk := DLayout.aligned (u.bytes d) (z.controls d).layout cut.cold
    cut.done.complete (z.controls d).votes x.r
  have active := (DLayout.byRow_iff walk _ j).mpr row.result.positions.matched.2.2.2.2.symm
  have emit := ((z.port d).capture.locations (x := x) active f).2.1
  have chosen := (row.read f).source.trans emit
  have read := g.ok.valueAgreement (((o.ordered d).cell x f).read)
  exact ⟨chosen,read.trans ((congrArg g.p.writeValue chosen).trans (path.emit f))⟩

abbrev CellsAt (v : Pair.Trace B) (n : Nat) (g : Graph) :=
  ∀ d, Direct.Row v d n → F → g.E

structure EndToEnd (z : DeviceView v n u g) (o : Observers z)
    (m : ∀ d, Direct.Map v d n g.E g.A) (fill pull : CellsAt v n g) : Prop where
  final : Final z o g.p g.x m
  each : ∀ d, ∀ x : Direct.Row v d n,
    ∃ j w t, Through z o (m d) x j w t (fill d x) (pull d x)

theorem Final.observed (result : Final z o g.p g.x m) (fill pull : CellsAt v n g)
    (stored : ∀ d, ∀ x : Direct.Row v d n, ∀ f,
      g.x.readsFrom (pull d x f) = fill d x f ∧
      g.x.readValue (pull d x f) = (u.bytes d).wire x f) :
    EndToEnd z o m fill pull := by
  obtain ⟨_,joined⟩ := result.together
  exact ⟨result,fun d x => joined.through x (stored d x)⟩

#assert_proof_axioms Stack.Joined.through
#assert_proof_axioms Final.observed
#print axioms Final.observed
end Q1.Progress.Output.Dispatch
