import LWCompare
import W2Transport

/-! Transport of an arbitrary supplied device, on the original trace.
Row clocks and RF witnesses of Late join the same concrete events at
the second cut. No reference construction or new completion is used. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal Entrance
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 49152
set_option maxHeartbeats 7000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}
    (q : Supplied u fit h done) (p : Provider v k) (stop : v.Finished k)

def Carries :=
  let z := W2.reindex q p stop
  let l := q.placed.view (rings u h done fit)
  let r := z.placed.view (rings u p stop fit)
  ∀ d, ∀ b : Direct.Row v d k,
    let a := W2.old (atCut h.cold done) (atCut p.cold stop) b
    ∃ i j w t, EvidenceAt q a i w t ∧ EvidenceAt z b j w t ∧
      i.1 = j.1 ∧ i.2.val = j.2.val ∧
      ((l.plan d).q i.1 a.r).stop i.2.val = ((r.plan d).q j.1 b.r).stop j.2.val ∧
      ∀ f,
        let emit := (l.port d).capture.ev i.1 a.r (.emit i.2 f)
        let later := (r.port d).capture.ev j.1 b.r (.emit j.2 f)
        let sample := DHost.sample (q.observers.host d) a f
        let device := (q.source.m d).read a (.output f)
        q.source.write d a f = z.source.write d b f ∧
        q.source.read d a f = z.source.read d b f ∧
        emit = later ∧ sample = DHost.sample (z.observers.host d) b f ∧
        device = (z.source.m d).read b (.output f) ∧
        q.source.g.x.readsFrom sample = emit ∧ q.source.g.x.readsFrom device = emit ∧
        q.source.g.x.readValue sample = z.source.g.x.readValue (DHost.sample (z.observers.host d) b f)

theorem carries : Carries q p stop := by
  let z := W2.reindex q p stop
  intro d b
  let a := W2.old (atCut h.cold done) (atCut p.cold stop) b
  obtain ⟨_,i,j,w,t,left,right,batch,answers⟩ := (q.agree z).2 d a.r a.item a.actual
  have old := evidence q a left
  have newer := evidence z b right
  have x := left.row.result.positions.matched
  have y := right.row.result.positions.matched
  refine ⟨i,j,w,t,old,newer,x.1.symm.trans y.1,x.2.1.symm.trans y.2.1,batch,?_⟩
  intro f
  have o := old.readback f
  have n := newer.readback f
  refine ⟨rfl,rfl,?_,rfl,rfl,o.2.1,o.2.2.1,answers f⟩
  exact o.2.1.symm.trans n.2.1

structure Preserved (q : Supplied u fit h done) (p : Provider v k) (stop : v.Finished k) : Prop where
  graph : (W2.reindex q p stop).source.g = q.source.g
  answers : OutputAt (W2.reindex q p stop)
  agree : q.Agree (W2.reindex q p stop)
  events : Carries q p stop
  plan : ∀ d, (channels u h done fit d).plan = (channels u p stop fit d).plan
  clock : ∀ d c, HEq ((channels u h done fit d).clock c) ((channels u p stop fit d).clock c)
  captures : ∀ d, HEq ((W2.reindex q p stop).placed.received d) (q.placed.received d)
  hosts : ∀ d, (W2.reindex q p stop).observers.host d = q.observers.host d
  unchanged : W2.reindex q h done = q
  back : W2.reindex (W2.reindex q p stop) h done = q
  compose : ∀ l, ∀ y : Provider v l, ∀ fin : v.Finished l,
    W2.reindex (W2.reindex q p stop) y fin = W2.reindex q y fin

theorem preserved : Preserved q p stop :=
  ⟨W2.preserve q p stop,output _,(W2.reuse q p stop).2.1,carries q p stop,
    W2Cut.plans u fit h done p stop,W2Cut.clockEq u fit h done p stop,
    fun d => (W2.identities q p stop d).2.2.2,fun d => (W2.identities q p stop d).2.2.1,
    W2.identity q,W2.inverse q p stop,fun _ => W2.compose q p stop⟩

#assert_proof_axioms carries
#assert_proof_axioms preserved
#print axioms preserved
end Q1.Progress.Output.Dispatch.Late
