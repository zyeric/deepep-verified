import AMOpenSlice

/-! At the same cut compare an original logical execution with a
single successful continuation's device graph. Each pair of reads
records the actual source, value, cause, and same-address equality on
each side. A live logical deposit is sufficient for the device put.
The converse would confuse the two posting clocks. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
open Entrance
open Q1.Progress.Evening (Provider)
open CommVerify.DeepEP.Normal (F Use XWord)
open CommVerify.EventGraph (Execution)
open EveningC (Read)
open _root_.W2.Stream (Issue Ended Posting Event load fill pull deposit take stage fetch prefixAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 17500000

variable {B : Launch} {v w : Pair.Trace B} {k n m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {cold : v.state 0 = Pair.initial B} {p : Posting v}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

theorem readAt (main : Endpoint z) {r s : z.source.g.E} {a : Nat}
    (full : Read z.source.g.p z.source.g.x r s a) (live : W2.Full.prefixAt z k r) :
    Read (maskP z.source.g.p (W2.Full.prefixAt z k))
      (maskX z.source.g.x (W2.Full.prefixAt z k)) r s a := by
  have before := main.data.timing.family.past k _ _ full.earlier live
  exact ⟨_root_.W2.Mask.rd.mpr ⟨live,full.read⟩,_root_.W2.Mask.wr.mpr ⟨before,full.write⟩,
    full.same,⟨before,live,full.earlier⟩,full.source,full.loaded,full.stored⟩

theorem fields (f : F) : ∃ a : Use, a.field = f := by
  cases f with
  | x b => exact ⟨.x b,rfl⟩
  | mask => exact ⟨.mask 0,rfl⟩
  | domain => exact ⟨.domain 0,rfl⟩
  | idx i => exact ⟨.idx i,rfl⟩
  | weight i => exact ⟨.weight i,rfl⟩

def Copied (z : Supplied u fit h done) (same : Viability.PairedSame v w n)
    (cold : v.state 0 = Pair.initial B) (le : k ≤ n) (R : Event p → Event p → Prop)
    (X : Execution (Event p) Nat) (i : Issue v) (lt : i.start < k) (a : Use) :=
  let y := row same done i (Nat.lt_of_lt_of_le lt le)
  let r := z.source.m i.d
  let P := ordered (prefixAt u.bytes cold p k) R
  let Q := maskP z.source.g.p (W2.Full.prefixAt z k)
  let Y := maskX z.source.g.x (W2.Full.prefixAt z k)
  let f := a.field
  let put := r.writer y (.slot a)
  CopyAt u k p P X i f ∧
  Read Q Y (r.read y (.rdma f)) (r.writer y (.rdma f)) (i.word u.bytes f) ∧
  Read Q Y (z.source.read i.d y f) (z.source.write i.d y f) (i.word u.bytes f) ∧
  Y.cause (r.read y (.rdma f)) (z.source.write i.d y f) ∧
  Y.cause (z.source.read i.d y f) put ∧
  Q.address (r.read y (.rdma f)) = r.addr (Direct.cell y (.rdma f)) ∧
  Q.address put = r.addr (Direct.cell y (.slot a)) ∧
  Q.access put = .write ∧ Q.writeValue put = X.readValue (pull p i f) ∧
  ∀ sent : p.sent i, p.tick i < k → P.writeValue (deposit p ⟨i,sent⟩ f) = Q.writeValue put

theorem copied (main : Endpoint z) (same : Viability.PairedSame v w n)
    (le : k ≤ n) (s : Slice u cold k R X) (i : Issue v) (lt : i.start < k) (a : Use) :
    Copied z same cold le R X i lt a := by
  let y := row same done i (Nat.lt_of_lt_of_le lt le)
  obtain ⟨_,t,_,ev,_,time,calendar,_⟩ := receipt main same i (Nat.lt_of_lt_of_le lt le)
  have now : t.copy < k := by rw [time]; exact lt
  have source := s.copy i lt a.field
  have pass := ev.audit.operands a
  have mem := (z.source.provider i.d).memory
  have get := (calendar (.load a.field) k).mpr now
  have fillTime := (calendar (.fill a.field) k).mpr now
  have pullTime := (calendar (.pull a.field) k).mpr now
  have put := (calendar (.put a) k).mpr now
  have value : z.source.g.p.writeValue ((z.source.m i.d).writer y (.slot a)) =
      X.readValue (pull p i a.field) := pass.target.stored.trans source.buffer.loaded.symm
  exact ⟨source,readAt main pass.landing get,readAt main pass.buffer pullTime,
    ⟨get,fillTime,pass.inbound⟩,⟨pullTime,put,pass.outbound⟩,
    (mem.rdma a.field).load y,(mem.slot a).store y,
    _root_.W2.Mask.wr.mpr ⟨put,pass.target.write⟩,value,
    fun sent early => (source.posted sent early).2.1.trans value.symm⟩

/-- A read at the earlier logical cut is compared to the device
write. Return the eventual host source separately, with the exact
membership test for the host. -/
def Received (z : Supplied u fit h done) (same : Viability.PairedSame v w n)
    (cold : v.state 0 = Pair.initial B) (le : k ≤ n) (R : Event p → Event p → Prop)
    (X : Execution (Event p) Nat) (e : Ended v) (lt : e.last < k)
    (a : Use) (b : XWord) (f : F) :=
  let i := e.issue
  let y := row same done i (Nat.lt_trans e.after (Nat.lt_of_lt_of_le lt le))
  let r := z.source.m i.d
  let Q := maskP z.source.g.p (W2.Full.prefixAt z k)
  let Y := maskX z.source.g.x (W2.Full.prefixAt z k)
  let out := r.writer y (.output f)
  let answer := X.readValue (fetch p e f)
  let host := DHost.sample (z.observers.host i.d) y f
  let key := i.item.key B
  Path u p (ordered (prefixAt u.bytes cold p k) R) X e a b f ∧
  Read Q Y (r.read y (.slot a)) (r.writer y (.slot a)) (X.readValue (take p e a)) ∧
  Read Q Y (r.read y (.tile b)) (r.writer y (.tile b)) (X.readValue (stage p e b)) ∧
  Y.cause (r.read y (.slot (.x b))) (r.writer y (.tile b)) ∧
  Y.cause (r.read y (.tile b)) (r.writer y (.output (.x b))) ∧
  (EveningC.Fields.slotInput f a → Y.cause (r.read y (.slot a)) out) ∧
  Q.address (r.read y (.tile b)) = r.addr (Direct.cell y (.tile b)) ∧
  Q.address out = r.addr (Direct.cell y (.output f)) ∧
  Q.access out = .write ∧ Q.writeValue out = answer ∧
  Lookup.answer z.observers i.d i.r key.1 key.2 f = some answer ∧
  (W2.Full.prefixAt z k host ↔ m ≤ k) ∧
  (m ≤ k → Read Q Y host out answer) ∧
  ∃ dev, host ≠ dev ∧ Read z.source.g.p z.source.g.x dev out answer ∧
    Read z.source.g.p z.source.g.x host out answer

theorem received (main : Endpoint z) (same : Viability.PairedSame v w n)
    (le : k ≤ n) (s : Slice u cold k R X) (e : Ended v) (lt : e.last < k)
    (a : Use) (b : XWord) (f : F) : Received z same cold le R X e lt a b f := by
  have early := Nat.lt_of_lt_of_le lt le
  let y := row same done e.issue (Nat.lt_trans e.after early)
  let d := e.issue.d
  let r := z.source.m d
  obtain ⟨_,t,_,ev,both,_,calendar,_⟩ := receipt main same e.issue (Nat.lt_trans e.after early)
  have line : Line w d e.issue.r m e.issue.item t := ev.path.batch.line
  have sameTime := clocks cold same e early line
  have now : t.finish < k := by rw [← sameTime]; exact lt
  have path := s.ending e lt a b f
  have target := ev.audit.operands a
  have hidden := ev.audit.bits b
  have provider := z.source.provider d
  have slot := readAt main target.target ((calendar (.slot a) k).mpr now)
  have tile := readAt main hidden.staged ((calendar (.tile b) k).mpr now)
  have emitLive (g : F) : W2.Full.prefixAt z k (r.writer y (.output g)) := by
    have tick := (W2PO.Sparse.Window.allRows z d y ev.path.batch.line g).2
    exact (main.data.timing.family.exactAt _ _ (.inl tick) k).mpr now
  have gate : W2.Full.prefixAt z k (DHost.sample (z.observers.host d) y f) ↔ m ≤ k :=
    ((main.schedule k).2.2 d y.r (y.item.row B d y.r) f).trans (main.schedule k).1
  have value : X.readValue (fetch p e f) = (u.bytes d).value y f :=
    path.snapshot.loaded.trans (congrFun (_root_.W2.Stream.result y ev.path.batch.line u.bytes) f)
  obtain ⟨ne,_,wr,dev,host,_⟩ := both f
  rw [← wr,← value] at dev host
  have link := ev.readback f
  refine ⟨path,?_,?_,
    ⟨(calendar (.slot (.x b)) k).mpr now,(calendar (.store b) k).mpr now,hidden.fill⟩,
    ⟨(calendar (.tile b) k).mpr now,emitLive (.x b),hidden.emit⟩,
    fun needed => ⟨(calendar (.slot a) k).mpr now,emitLive f,
      (provider.links.scalar y f a needed).cause z.source.g.ok⟩,
    (provider.memory.tile b).load y,
    (ev.audit.fetch f).same.trans (provider.memory.destination y f),
    _root_.W2.Mask.wr.mpr ⟨emitLive f,host.write⟩,host.stored,
    link.2.2.2.2.2.trans (congrArg some host.loaded),gate,
    fun reached => readAt main host (gate.mpr reached),_,ne,dev,host⟩
  · rw [path.slotRead.loaded]
    exact slot
  rw [path.tileRead.loaded]
  exact tile

#assert_proof_axioms readAt
#assert_proof_axioms fields
#assert_proof_axioms copied
#assert_proof_axioms received
#print axioms copied
#print axioms received
end Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
