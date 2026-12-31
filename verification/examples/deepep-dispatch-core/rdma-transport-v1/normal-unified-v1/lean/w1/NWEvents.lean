import LWRise

/-! Compare supplied endpoints only at the same tape, cut, row, plan
position, service clock and release. A host sample, B.fetch and the
cell provider's output read are named separately. Only the first two
are necessarily distinct. The comparison never transports graph order. -/
namespace Q1.Progress.Output.Dispatch.Late.Night
open CommVerify.DeepEP.Normal Entrance
open Q1.Progress.Evening (Provider)
open _root_.W2.Mask (program execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 11000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}
    (q z : Supplied u fit h done) (x : Direct.Row v d n)
    {j : (channels u h done fit d).plan.Event x.r} {w : Clocks} {k : Nat}

/-- Use row identity to transport exact witnesses, including their clocks. -/
theorem matchReceipt (a : EvidenceAt q x j w k) : EvidenceAt z x j w k := by
  obtain ⟨i,t,l,b,_⟩ := entry z x
  have ij : i = j := Safe.Credit.keyUnique (channels u h done fit d).plan _ _
    (b.mirror.fields.matched.2.2.2.1.symm.trans a.mirror.fields.matched.2.2.2.1)
  subst i
  have tw : t = w := b.path.batch.line.unique a.path.batch.line
  subst t
  have lk : l = k := a.path.unique l b.path.batch
  subst l
  exact b

/-- RF on two actual, distinct events. This assertion includes
causality, typed reads and writes, same address and stored values. -/
def BothReads (q : Supplied u fit h done) (x : Direct.Row v d n)
    (j : (channels u h done fit d).plan.Event x.r) :=
  let cap := ((q.placed.view (rings u h done fit)).port d).capture
  let p := q.source.g.p
  let y := q.source.g.x
  ∀ f : F,
    let host := DHost.sample (q.observers.host d) x f
    let dev := cap.ev j.1 x.r (.fetch j.2 f)
    let out := cap.ev j.1 x.r (.emit j.2 f)
    let result := (u.bytes d).value x f
    host ≠ dev ∧
    (Stack.output (q.placed.view (rings u h done fit)) d).read x (.output f) = dev ∧
    (q.source.m d).writer x (.output f) = out ∧
    EveningC.Read p y dev out result ∧ EveningC.Read p y host out result ∧
    EveningC.Read p y ((q.source.m d).read x (.output f)) out result

theorem bothReads (a : EvidenceAt q x j w k) : BothReads q x j := by
  let view := q.placed.view (rings u h done fit)
  let cap := (view.port d).capture
  have walk := DLayout.aligned (u.bytes d) (view.controls d).layout h.cold
    done.complete (view.controls d).votes x.r
  have active := (DLayout.byRow_iff walk _ j).mpr
    a.path.row.result.positions.matched.2.2.2.2.symm
  intro f
  have loc := (cap.locations (x := x) active f).2.2
  have ne := q.observers.distinct d x f
  have dev := a.path.row.result.data.output f
  obtain ⟨writer,rf,_,_,value,_⟩ := a.readback f
  have cell := a.audit.fetch f
  rw [writer] at cell
  refine ⟨fun eq => ne (eq.trans loc.symm),loc,writer,?_,?_,cell⟩
  · exact EveningC.readOf q.source.g.ok
      ((cap.device j.1 x.r).place.reader (r := .fetch j.2 f) rfl)
      (cap.fetchAfter j f) dev.1 dev.2
  exact EveningC.readOf q.source.g.ok ((q.observers.ordered d).cell x f).read
    (a.path.row.visible (atCut h.cold done) f) rf value

/-- The observation function contains the actual load at every stage.
Dependencies on the launch, tape, cut and input are shared, so a client
can also inspect the original key, ticket, row and generation. -/
def observe (q : Supplied u fit h done) (d : D) (x : Direct.Row v d n)
    (s : Direct.Stage) : Nat := q.source.g.x.readValue ((q.source.m d).read x s)

theorem observe_eq : observe q = observe z := by
  funext d x s
  have a := ((q.source.provider d).binding.prefix x).values
  have b := ((z.source.provider d).binding.prefix x).values
  cases s with
  | rdma f => exact (a.rdma f).trans (b.rdma f).symm
  | slot r => exact (a.slot r).trans (b.slot r).symm
  | tile t => exact (a.tile t).trans (b.tile t).symm
  | output f => exact (a.output f).trans (b.output f).symm

def Correspond (q z : Supplied u fit h done) :=
  Lookup.answer q.observers = Lookup.answer z.observers ∧ observe q = observe z ∧
  (∀ d, ∀ a : Direct.Row v d n, ∀ i t l, EvidenceAt q a i t l ↔ EvidenceAt z a i t l) ∧
  ∀ d, ∀ a : Direct.Row v d n, ∃ i t l,
    EvidenceAt q a i t l ∧ EvidenceAt z a i t l ∧ BothReads q a i ∧ BothReads z a i ∧
    (∀ s, q.source.g.x.readsFrom ((q.source.m d).read a s) = (q.source.m d).writer a s ∧
      z.source.g.x.readsFrom ((z.source.m d).read a s) = (z.source.m d).writer a s) ∧
    ∀ f, q.source.g.x.readsFrom (q.source.read d a f) = q.source.write d a f ∧
      z.source.g.x.readsFrom (z.source.read d a f) = z.source.write d a f ∧
      q.source.g.x.readValue (q.source.read d a f) = z.source.g.x.readValue (z.source.read d a f)

theorem correspond : Correspond q z := by
  refine ⟨allAnswers q z,observe_eq q z,
    fun _ a _ _ _ => ⟨matchReceipt q z a,matchReceipt z q a⟩,?_⟩
  intro d a
  obtain ⟨i,t,l,p,_⟩ := entry q a
  have r := matchReceipt q z a p
  refine ⟨i,t,l,p,r,bothReads q a p,bothReads z a r,
    fun s => ⟨p.path.compares.source s,r.path.compares.source s⟩,?_⟩
  intro f
  have src := q.source.stored d a f
  have dst := z.source.stored d a f
  exact ⟨src.1,dst.1,src.2.trans dst.2.symm⟩

/-- A client can inspect results at every key (including absence),
the entire stage table and the full receipt relation. -/
def receipt (q : Supplied u fit h done) (d : D) (x : Direct.Row v d n) :=
  fun i t l => EvidenceAt q x i t l

theorem factor (same : Correspond q z) {α : Sort _}
    (client : (D → R → S → Nat → F → Option Nat) →
      (∀ d, Direct.Row v d n → Direct.Stage → Nat) →
      (∀ d, ∀ x : Direct.Row v d n, (channels u h done fit d).plan.Event x.r →
        Clocks → Nat → Prop) → α) :
    client (Lookup.answer q.observers) (observe q) (receipt q) =
      client (Lookup.answer z.observers) (observe z) (receipt z) := by
  have eq : receipt q = receipt z := by
    funext d a i t l
    exact propext (same.2.2.1 d a i t l)
  rw [same.1,same.2.1,eq]

/-- Reuse the actual completion mask. No second completed graph,
or extra equalities for inactive reads, are needed. -/
theorem restricted (family : W2.Full.AllCuts q) (a : EvidenceAt q x j w k) (m : Nat) :
    let live := W2.Full.prefixAt q m
    let p := program q.source.g.p live
    let y := execution q.source.g.x live
    let cap := ((q.placed.view (rings u h done fit)).port d).capture
    (∀ op : W2.Full.Op, live (op.event q.source x) ↔ op.tick w < m) ∧
    ∀ f : F,
      let emit := cap.ev j.1 x.r (.emit j.2 f)
      let fetch := cap.ev j.1 x.r (.fetch j.2 f)
      let sample := DHost.sample (q.observers.host d) x f
      (live emit ↔ w.finish < m) ∧
      (live fetch → W2.Full.ReadAt q m fetch ((u.bytes d).value x f) ∧
        y.readsFrom fetch = emit ∧ live emit) ∧
      (live sample → W2.Full.ReadAt q m sample ((u.bytes d).value x f) ∧
        y.readsFrom sample = emit ∧ live emit) ∧
      (v.Finished m → p = q.source.g.p ∧ y = q.source.g.x ∧
        EveningC.Read p y fetch emit ((u.bytes d).value x f) ∧
        EveningC.Read p y sample emit ((u.bytes d).value x f)) := by
  constructor
  · intro op
    exact family.family.exactAt _ _ (.inr ⟨d,x,w,a.path.batch.line,op,rfl,rfl⟩) m
  intro f
  obtain ⟨_,_,wr,dev,host,_⟩ := bothReads q x a f
  have tick := (W2PO.Sparse.Window.allRows q d x a.path.batch.line f).2
  rw [wr] at tick
  refine ⟨family.family.exactAt _ _ (.inl tick) m,?_,?_,?_⟩
  · intro seen
    exact ⟨W2.Full.observedAt family _ _ seen dev.read dev.loaded.symm,dev.source,
      family.family.past m _ _ dev.earlier seen⟩
  · intro seen
    exact ⟨W2.Full.observedAt family _ _ seen host.read host.loaded.symm,host.source,
      family.family.past m _ _ host.earlier seen⟩
  intro stop
  have all : ∀ i, W2.Full.prefixAt q m i := fun _ => .inl stop
  obtain ⟨pr,ex⟩ := _root_.W2.Mask.entire all q.source.g.p q.source.g.x
  exact ⟨pr,ex,pr.symm ▸ (ex.symm ▸ dev),pr.symm ▸ (ex.symm ▸ host)⟩

#assert_proof_axioms matchReceipt
#assert_proof_axioms bothReads
#assert_proof_axioms observe_eq
#assert_proof_axioms correspond
#assert_proof_axioms factor
#assert_proof_axioms restricted
#print axioms correspond
#print axioms restricted
end Q1.Progress.Output.Dispatch.Late.Night
