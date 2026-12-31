import LWReuseAt

/-! A single witness, shared by the byte plan, the cell graph and the reader.
The two positions are kept separate.  A service clock includes the retry
history via its original trace and is never decoded from a final row. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 5500000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    (q : Supplied u fit h done)

structure EvidenceAt (q : Supplied u fit h done) (x : Direct.Row v d n)
    (j : (channels u h done fit d).plan.Event x.r) (w : Clocks) (k : Nat) : Prop where
  path : Through (q.placed.view (rings u h done fit)) q.observers (q.source.m d)
    x j w k (q.source.write d x) (q.source.read d x)
  mirror : (channels u h done fit d).Agree (q.source.provider d).binding (q.placed.run d) x j
  clock : let b := channels u h done fit d
          ((b.plan.chan j.1).stamp x.r j.2).inspect = w.inspect ∧
          (b.clock j.1).last x.r j.2 = w.copy ∧ (b.clock j.1).done x.r j.2 = w.wait ∧
          (b.plan.q j.1 x.r).batch j.2 = taken (v.channel j.1) d x.r (w.finish + 1)
  identified : EveningC.Identifies x j.1 x.item.source x.r x.item.ticket
  rdma : address x.item.ticket = address (((channels u h done fit d).plan.chan j.1).selectedAt x.r j.2).2
  nvl : address x.item.point.index = address j.2.val
  invoice : 4 ≤ x.item.ticket → ∃ t, Funding.Grant v d n x.item w t ∧
    ∀ t', Funding.Grant v d n x.item w t' → t' = t
  reuse : Retry.ReuseAt q x w
  audit : EveningC.Audit h.cold (u.bytes d) q.source.g.p q.source.g.x
    (q.source.m d) (q.source.w d) x
  readback : ∀ f, let z := q.placed.view (rings u h done fit)
                  let m := q.source.m d
                  let X := q.source.g.x
                  let sample := DHost.sample (q.observers.host d) x f
                  let emit := (z.port d).capture.ev j.1 x.r (.emit j.2 f)
                  let key := x.item.key B
                  m.writer x (.output f) = emit ∧
                  X.readsFrom sample = emit ∧
                  X.readsFrom (m.read x (.output f)) = emit ∧
                  X.readValue sample = X.readValue (m.read x (.output f)) ∧
                  X.readValue sample = Q.spec ((u.bytes d).input x.r) key.1 key.2 f ∧
                  Lookup.answer q.observers d x.r key.1 key.2 f = some (X.readValue sample)

theorem evidence (x : Direct.Row v d n) {j w k}
    (p : Through (q.placed.view (rings u h done fit)) q.observers (q.source.m d)
      x j w k (q.source.write d x) (q.source.read d x)) : EvidenceAt q x j w k := by
  have result := q.checked
  let b := channels u h done fit d
  have matched : Bridge.Matches B d x.item b.plan x.r j := p.row.result.positions.matched
  have mir := b.agreeAt (q.source.provider d).binding (q.placed.run d)
    (fun c => (result.1.projection d c).2.1) x j matched
  obtain ⟨w',other,times⟩ := mir.time
  have eq := other.unique p.batch.line
  subst w'
  refine ⟨p,mir,times,⟨matched.1,rfl,rfl,rfl⟩,?_,congrArg address matched.2.1,
    Funding.grant (atCut h.cold done) h p.batch.line,Retry.reuseAt q x w p.batch.line,(q.source.provider d).audit x,?_⟩
  · exact congrArg address (congrArg Prod.snd matched.2.2.1).symm
  intro f
  have host := (p.fromPrivate f).1
  have seen := (result.1.same d x f).2.1
  have rf := (result.1.same d x f).2.2.2
  exact ⟨seen.source.symm.trans host,host,rf.symm.trans host,p.fromOutput f,seen.value,
    (result.2.1.read _ _ _ _ f _).mpr ⟨x.actual.eligible,seen.value⟩⟩

theorem EvidenceAt.unique {x : Direct.Row v d n} {i j w t k l}
    (a : EvidenceAt q x i w k) (b : EvidenceAt q x j t l) :
    i = j ∧ w = t ∧ k = l := by
  obtain ⟨eq,eq'⟩ := b.path.row.once i w a.path.row.result
  subst i
  subst w
  exact ⟨rfl,rfl,b.path.unique k a.path.batch⟩

def Entry (q : Supplied u fit h done) (x : Direct.Row v d n) :=
  ∃ j w k, EvidenceAt q x j w k ∧
    ∀ i t l, EvidenceAt q x i t l → i = j ∧ t = w ∧ l = k

theorem entry (x : Direct.Row v d n) : Entry q x := by
  obtain ⟨j,w,k,p⟩ := q.checked.1.through.each d x
  have a := evidence q x p
  exact ⟨j,w,k,a,fun _ _ _ b => EvidenceAt.unique q b a⟩

#assert_proof_axioms evidence
#assert_proof_axioms EvidenceAt.unique
#assert_proof_axioms entry
#print axioms entry
end Q1.Progress.Output.Dispatch.Late
