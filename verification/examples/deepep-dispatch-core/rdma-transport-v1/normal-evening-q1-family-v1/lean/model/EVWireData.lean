import EVWireEdges

/-! The data component uses the selected H and Y throughout. Each old
read lifts directly, including at a cut. The converse for arbitrary
reads needs reflection only out of a writer. For any already established
read, the stronger unique-source cut test follows without reflection. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting Event Issue)
open _root_.W2.Mask (rd wr)
open EveningC (Read)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}
    {z : Supplied u fit h done} {p : Posting v}
    {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {r w : Carrier z p} {value : Nat}

local notation "oldP" => base z p H
local notation "newP" => code z p H
local notation "newX" => run z p H Y
local notation "both" => slice z p
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

theorem dataRead (hit : Read oldP Y r w value) :
    Read newP newX (.inl r) (.inl w) value :=
  ⟨hit.read,hit.write,congrArg Sum.inl hit.same,.one hit.earlier,
    congrArg Sum.inl hit.source,hit.loaded,hit.stored⟩

theorem dataReadAt (k : Nat)
    (hit : Read (maskP oldP (Live z p k)) (maskX Y (Live z p k)) r w value) :
    Read (maskP newP (both k)) (maskX newX (both k)) (.inl r) (.inl w) value :=
  ⟨rd.mpr (rd.mp hit.read),wr.mpr (wr.mp hit.write),congrArg Sum.inl hit.same,
    ⟨hit.earlier.1,hit.earlier.2.1,.one hit.earlier.2.2⟩,
    congrArg Sum.inl hit.source,hit.loaded,hit.stored⟩

/-- The candidate writer ranges over the entire sum, including controls.
Even an equal-valued replacement cannot pass the exact RF test. -/
theorem dataExactAt (g : Recorded z p H Y) (hit : Read oldP Y r w value)
    (k : Nat) (writer : Carrier z p ⊕ Pulse.Node) (val : Nat) :
    Read (maskP newP (both k)) (maskX newX (both k)) (.inl r) writer val ↔
    writer = .inl w ∧ val = value ∧ Live z p k r := by
  constructor
  · intro read0
    have old := dataRead hit
    exact ⟨read0.source.symm.trans old.source,read0.loaded.symm.trans old.loaded,
      read0.earlier.2.1⟩
  rintro ⟨rfl,rfl,seen⟩
  exact dataReadAt k ((retained_iff (g.actual.restriction k) hit).mpr seen)

theorem dataWhen (g : Recorded z p H Y) (hit : Read oldP Y r w value) (k : Nat) :
    Read (maskP newP (both k)) (maskX newX (both k)) (.inl r) (.inl w) value ↔
    Live z p k r :=
  ⟨fun read0 => read0.earlier.2.1,
    fun seen => (dataExactAt g hit k _ _).mpr ⟨rfl,rfl,seen⟩⟩

/-- The view may use a different posting. Its Seen test already accounts
for the gate of the representative in the fixed data graph. -/
theorem dataView (g : Recorded z p H Y)
    {q : Posting v} {R : Event q → Event q → Prop} {X : Execution (Event q) Nat}
    (view0 : View z p H Y q R X) {i : Event q} (rep : Represents z p i r)
    (typed : (_root_.W2.Stream.trace u.bytes h.cold q).access i = .read) :
    Represents z p (X.readsFrom i) (Y.readsFrom r) ∧
    Read newP newX (.inl r) (.inl (Y.readsFrom r)) (X.readValue i) ∧
    ∀ k writer val, Read (maskP newP (both k)) (maskX newX (both k)) (.inl r) writer val ↔
      writer = .inl (Y.readsFrom r) ∧ val = X.readValue i ∧ Seen z q k i := by
  obtain ⟨src,hit,_⟩ := view0.reads i r rep typed
  exact ⟨src,dataRead hit,fun k writer val => (dataExactAt g hit k writer val).trans
    (and_congr Iff.rfl (and_congr Iff.rfl ((view0.labels i r rep).2.2 k).symm))⟩

/-- Every check, including a skipped ticket, keeps the recorded branch
and exact physical mask. The writer may be visible before inspection. -/
theorem dataCheck (g : Recorded z p H Y) (x : Checks p) :
    ∃ d c s l j t send land i close report pack,
      CheckRecord z p (Join.guarded u h.cold p n) (Join.witness z p) H Y x d c s l j t send land i close report ∧
      InspectionWindow z p (Join.witness z p) H x d c s j t pack land i ∧
      Read newP newX (.inl (.inr x)) (.inl (.inl (H x))) (Y.readValue (.inr x)) ∧
      (∀ k, both k (.inl (.inl (H x))) ↔ land < k) ∧
      ∀ k writer val, Read (maskP newP (both k)) (maskX newX (both k))
        (.inl (.inr x)) writer val ↔ writer = .inl (.inl (H x)) ∧
        val = (B.mask s d ((B.slice c).first s+t)).val ∧ i < k := by
  obtain ⟨d,c,s,l,j,t,send,land,i,close,report,pack,row,window,_⟩ := g.checks x
  refine ⟨d,c,s,l,j,t,send,land,i,close,report,pack,row,window,
    dataRead row.joined,window.physical,?_⟩
  intro k writer val
  rw [dataExactAt g row.joined k writer val,row.mask,window.inspected k]

/-- One access port covers a data stage or a private buffer use.
The source store and reader need not share an availability clock. -/
theorem dataPort (fixed0 : OnGraph z) (g : Recorded z p H Y) (a : Channel.Port v n) :
    let read0 := a.read z.source
    let write0 := a.write z.source
    Read newP newX (.inl (.inl read0)) (.inl (.inl write0)) (a.word u) ∧
    (∀ k, both k (.inl (.inl write0)) ↔ a.storeTick < k) ∧
    ∀ k writer val, Read (maskP newP (both k)) (maskX newX (both k))
      (.inl (.inl read0)) writer val ↔
      writer = .inl (.inl write0) ∧ val = a.word u ∧ a.readTick < k ∧ a.ready k := by
  intro read0 write0
  have hit := deviceRead g.actual (a.physical z.source).1
  have gates := a.gates z p Issue.start fixed0.base.endpoint fixed0.host
  refine ⟨dataRead hit,fun k => (gates k).device,?_⟩
  intro k writer val
  exact (dataExactAt g hit k writer val).trans
    (and_congr Iff.rfl (and_congr Iff.rfl
      ((gates k).sample.trans (and_congr (gates k).readAt Iff.rfl))))

theorem dataPortPair (g : Recorded z p H Y) (a b : Channel.Port v n) :
    let ra := a.read z.source
    let wa := a.write z.source
    let wb := b.write z.source
    ((newP).address (.inl (.inl wa)) = (newP).address (.inl (.inl wb)) ↔ a.name = b.name) ∧
    ((newX).readsFrom (.inl (.inl ra)) = .inl (.inl wb) ↔ a.name = b.name ∧ a.gen = b.gen) ∧
    ((newX).coherence (.inl (.inl wa)) (.inl (.inl wb)) ↔ a.name = b.name ∧ a.gen < b.gen) := by
  intro ra wa wb
  have loc := (g.run.full a b).2
  refine ⟨⟨fun eq => loc.slot.mp (Sum.inl.inj eq),fun eq => congrArg Sum.inl (loc.slot.mpr eq)⟩,
    ?_,(g.actual.physicalCo wa wb).trans (loc.co z.source.g.ok)⟩
  change Sum.inl (Y.readsFrom (.inl ra)) = (.inl (.inl wb) : Carrier z p ⊕ Pulse.Node) ↔ _
  rw [(g.actual.physicalData ra).1]
  exact ⟨fun eq => loc.source.mp (Sum.inl.inj (Sum.inl.inj eq)),
    fun eq => congrArg Sum.inl (congrArg Sum.inl (loc.source.mpr eq))⟩

variable {d : D}

theorem dataMasks (g : Recorded z p H Y) (a : Visit v d n) :
    let x := probe a p
    let val := Y.readValue (.inr x)
    let src := H x
    src = (z.source.m d).writer a.row (.rdma .mask) ∧
    ∀ k, let P := maskP newP (both k)
         let T := maskX newX (both k)
         (Read P T (.inl (.inr x)) (.inl (.inl src)) val ↔ a.clock.inspect < k) ∧
         (Read P T (.inl (node z p a (.load .mask))) (.inl (.inl src)) val ↔ a.clock.copy < k) := by
  intro x val src
  obtain ⟨eq,first,last,cuts⟩ := (g.visits d a).reads
  refine ⟨eq,?_⟩
  intro k P T
  have gate := cuts k
  have test := g.actual.restriction k
  exact ⟨(dataWhen g first k).trans ((retained_iff test first).symm.trans gate.1),
    (dataWhen g last k).trans ((retained_iff test last).symm.trans gate.2)⟩

theorem dataOutputs (g : Recorded z p H Y) (a : Visit v d n) (f : CommVerify.DeepEP.Normal.F) :
    let host := DHost.sample (z.observers.host d) a.row f
    let dev := queueRead z a.row f
    let out := (z.source.m d).writer a.row (.output f)
    let val := a.word u (.output f)
    host ≠ dev ∧ ∀ k, let P := maskP newP (both k)
                      let T := maskX newX (both k)
                      (Read P T (.inl (.inl host)) (.inl (.inl out)) val ↔ n ≤ k) ∧
                      (Read P T (.inl (.inl dev)) (.inl (.inl out)) val ↔ n ≤ k) := by
  intro host dev out val
  obtain ⟨ne,queue,sample,_⟩ := queueNames z a.row f
  have first := deviceRead g.actual sample
  have second := deviceRead g.actual queue
  refine ⟨ne,?_⟩
  intro k P T
  have gate := ((g.visits d a).outputs f).2 k
  have test := g.actual.restriction k
  exact ⟨(dataWhen g first k).trans ((retained_iff test first).symm.trans gate.1),
    (dataWhen g second k).trans ((retained_iff test second).symm.trans gate.2)⟩

#assert_proof_axioms dataRead
#assert_proof_axioms dataReadAt
#assert_proof_axioms dataExactAt
#assert_proof_axioms dataWhen
#assert_proof_axioms dataView
#assert_proof_axioms dataCheck
#assert_proof_axioms dataPort
#assert_proof_axioms dataPortPair
#assert_proof_axioms dataMasks
#assert_proof_axioms dataOutputs
#print axioms dataExactAt
#print axioms dataPortPair
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
