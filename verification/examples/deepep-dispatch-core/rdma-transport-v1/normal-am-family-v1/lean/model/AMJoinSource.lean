import AMJoinOK
import AMGateWitness

/-! Select one writer function before choosing any execution or cut.
Initialization is handled by the supplied graph's coherence rule.
All later competing RDMA mask writes are covered by the provider
plane and project back to logical writes. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}

abbrev Checks (p : Posting v) := {i : Event p // Inspects i}

def Bound (z : Supplied u fit h done) (p : Posting v) (F : Checks p → z.source.g.E) :=
  ∀ i, Channel.Image p z.source ((_root_.W2.Stream.trace u.bytes h.cold p).fromWrite i.val) (F i)

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "img" => Channel.Image p z.source
variable {F : Checks p → z.source.g.E}

theorem checkReads (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) (i : Checks p) :
    (_root_.W2.Stream.trace u.bytes cold p).access i.val = .read :=
  (inspections (n := 0) cold p u _ i.property).1

theorem bind (fixed0 : OnGraph z) (p : Posting v) :
    ∃ F, Bound z p F ∧ ∀ G, Bound z p G → G = F := by
  have ok := (FieldOrder.canonical u h.cold p).1
  have source (i : Checks p) :
      ∃ w, Channel.Image p z.source ((_root_.W2.Stream.trace u.bytes h.cold p).fromWrite i.val) w := by
    have rd := checkReads u h.cold i
    have typed0 := ok.valid.rfIsWrite rd
    rw [(ok.reads i.val rd).source] at typed0
    obtain ⟨a,eq⟩ := (stores h.cold done p u _).mp typed0
    rw [← eq]
    exact ⟨_,.wr a⟩
  exact ⟨fun i => (source i).choose,fun i => (source i).choose_spec,
    fun G mem => funext (fun i => ((fixed0.images p).exactPair _ _ _ _ (mem i)
      (source i).choose_spec).mp rfl)⟩

theorem boundSource (binds : Bound z p F) (run : Running z p R X) (i : Checks p) :
    img (X.readsFrom i.val) (F i) := by
  rw [(run.exactRun.full.reads i.val (checkReads u h.cold i)).source]
  exact binds i

theorem checkStore (fixed0 : OnGraph z) (binds : Bound z p F)
    (run : Running z p R X) (i : Checks p) :
    ∃ d, ∃ a : Visit v d n,
      F i = (z.source.m d).writer a.row (.rdma .mask) ∧
      z.source.g.p.access (F i) = .write ∧ X.readValue i.val = z.source.g.p.writeValue (F i) ∧
      ∀ t k, _root_.W2.Stream.byCut (raw u.bytes h.cold p t) k i.val →
        W2.Full.prefixAt z k (F i) := by
  obtain ⟨d,a,rd,wr,_,data,gate,_⟩ := run.masks i.val i.property
  let port : Channel.Port v n := ⟨d,a,.data (.rdma .mask)⟩
  have hit := boundSource binds run i
  rw [rd.source] at hit
  have same := ((fixed0.images p).exactPair _ _ _ _ hit (.wr port)).mp rfl
  refine ⟨d,a,same,?_⟩
  rw [same]
  exact ⟨wr,data.symm,gate⟩

theorem laterWriter (fixed0 : OnGraph z) (binds : Bound z p F)
    (run : Running z p R X) (i : Checks p) (w : z.source.g.E)
    (co : z.source.g.x.coherence (F i) w) :
    ∃ j, img j w ∧ X.coherence (X.readsFrom i.val) j := by
  obtain ⟨d,a,same,_⟩ := checkStore fixed0 binds run i
  have plane := ((z.source.provider d).memory.rdma .mask)
  obtain ⟨_,ww,addr⟩ := z.source.g.ok.coherenceTyped co
  rw [same] at addr
  rcases plane.cover a.row w ww (addr.symm.trans (plane.store a.row)) with init|⟨y,_,eq⟩
  · have rev := z.source.g.ok.initializationCoherent ww (plane.writer a.row) addr.symm init
      (plane.regular a.row)
    rw [same] at co
    exact (z.source.g.ok.coherenceIrrefl w (z.source.g.ok.coherenceTrans rev co)).elim
  obtain ⟨time,path⟩ := Output.line h.cold y.actual
  let b : Channel.Port v n := ⟨d,⟨y,time,path⟩,.data (.rdma .mask)⟩
  have hit : img (b.wr p) w := by rw [eq]; exact .wr b
  exact ⟨_,hit,(run.conflicts _ _ _ _ (boundSource binds run i) hit).2.1.mpr co⟩

theorem sourceJoin (fixed0 : OnGraph z) (binds : Bound z p F)
    (run : Running z p R X) (exact0 : Realizes z p z.source.g.x.cause X) :
    ReadJoin orig z.source.g.p X z.source.g.x img Inspects F :=
  ⟨⟨exact0,fun _ _ _ _ a b => (fixed0.images p).exactPair _ _ _ _ a b⟩,
    checkReads u h.cold,boundSource binds run,
    fun i => (checkStore fixed0 binds run i).choose_spec.choose_spec.2.1,
    fun i => (checkStore fixed0 binds run i).choose_spec.choose_spec.2.2.1,
    laterWriter fixed0 binds run⟩

#assert_proof_axioms bind
#assert_proof_axioms boundSource
#assert_proof_axioms checkStore
#assert_proof_axioms laterWriter
#assert_proof_axioms sourceJoin
#print axioms sourceJoin
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
