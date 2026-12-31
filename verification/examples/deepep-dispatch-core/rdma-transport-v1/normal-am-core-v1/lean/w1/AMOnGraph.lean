import AMAtRead
import AMFetchRead
import AMFieldFaithful
import AMFieldThin

/-! One source and one actual execution. The observation quantifiers
do not choose the graph, the execution or which reader a label names. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Posting Issue Ended byCut)
open EveningC.SerialCut (program)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {tick : Issue v → Nat}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}

structure OnGraph (z : Supplied u fit h done) : Prop where
  base : AllAt z
  apart : Separates z.source
  host : HostSource z
  ends : FetchCut.Interior z
  images : ∀ q : Posting v, Channel.Fixed q z.source h.cold

theorem onGraph (main : Endpoint (W2.Rise.model u fit h done)) :
    OnGraph (W2.Rise.model u fit h done) :=
  ⟨allAt _ main,canonicalSep u fit h done,canonicalHost u fit h done,
    canonicalInterior u fit h done,canonicalFixed u fit h done⟩

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "alt" => raw u.bytes h.cold p tick
local notation "prog" => ordered (program sch) R
local notation "here" => byCut alt k
local notation "live" => W2.Full.prefixAt z k

structure MatchedCut (z : Supplied u fit h done) (p : Posting v)
    (tick : Issue v → Nat) (R : Event p → Event p → Prop) (X : Execution (Event p) Nat)
    (k : Nat) : Prop where
  slice : RawSlice u h.cold p tick R X k
  allReads : ∀ i, (maskP (ordered (program (_root_.W2.Stream.trace u.bytes h.cold p)) R)
      (byCut (raw u.bytes h.cold p tick) k)).access i = .read →
    CoveredRead z k (maskX X (byCut (raw u.bytes h.cold p tick) k)) i
  pairs : ∀ a b : Channel.Port v n, Channel.Port.Correspond z tick a b k R X ↔
    (a.readTick < k ∧ a.ready k) ∧ (b.readTick < k ∧ b.ready k)
  table : Cell (maskX X (byCut (raw u.bytes h.cold p tick) k)) k = Visible z k

theorem atCut_iff (fixed0 : OnGraph z) (g : Builds u h.cold p R) (ok : Consistent prog X) :
    MatchedCut z p tick R X k ↔ ∀ q : Ended v, q.last < k → tick q.issue < k := by
  have entry := fixed0.base.endpoint
  have local0 := rawSlice_iff u h.cold p tick g ok k
  refine ⟨fun point => local0.mp point.slice,fun le => ?_⟩
  have cut := local0.mpr le
  exact ⟨cut,fun _ rd => Channel.sourceAt entry fixed0.host (fixed0.images p) cut.reads rd,
    fun a b => Channel.Port.together z tick a b entry fixed0.host fixed0.apart g ok le,
    congrFun (fixed0.base.any p R X ok).1 k⟩

structure Running (z : Supplied u fit h done) (p : Posting v)
    (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) : Prop where
  exactRun : FieldOrder.Faithful u h.cold p R X
  table : Cell X = Visible z
  terminal : Returns z X
  anyCut : ∀ t k, MatchedCut z p t R X k ↔ ∀ q : Ended v, q.last < k → t q.issue < k
  allCuts : ∀ t, (∀ k, MatchedCut z p t R X k) ↔ ∀ q : Ended v, t q.issue ≤ q.last
  calendar : ∀ t, ((∀ k, MatchedCut z p t R X k) ∧ CalendarAt u h.cold t R X) ↔
    NoBack (raw u.bytes h.cold p t) X
  full : ∀ a b : Channel.Port v n, Channel.Port.Compare a b h.cold z.source R X
  conflicts : ∀ i j e f, Channel.Image p z.source i e → Channel.Image p z.source j f →
    let L := program (_root_.W2.Stream.trace u.bytes h.cold p)
    (L.address i = L.address j ↔ z.source.g.p.address e = z.source.g.p.address f) ∧
    (X.coherence i j ↔ z.source.g.x.coherence e f) ∧
    (conflict L i j → (X.cause i j ↔ z.source.g.x.cause e f))
  observations : ∀ i e, Channel.Image p z.source i e →
    let s := _root_.W2.Stream.trace u.bytes h.cold p
    (s.access i = .read → X.readValue i = z.source.g.x.readValue e ∧
      Channel.Image p z.source (X.readsFrom i) (z.source.g.x.readsFrom e)) ∧
    (s.access i = .write → s.value i = z.source.g.p.writeValue e)
  masks : ∀ i, Inspects i → Inspected z p R X i

theorem running (fixed0 : OnGraph z) (g : Builds u h.cold p R) (ok : Consistent prog X) :
    Running z p R X := by
  have faithful := (observation_iff u h.cold p ok).mpr
    (fun i j e => (g i j (servedSub u h.cold p i j e)).causal ok)
  obtain ⟨tab,answer,_⟩ := fixed0.base.any p R X ok
  have all (t) : (∀ k, MatchedCut z p t R X k) ↔ ∀ q : Ended v, t q.issue ≤ q.last := by
    constructor
    · intro each q
      exact Nat.le_of_lt_succ ((atCut_iff fixed0 g ok).mp (each (q.last+1)) q (Nat.lt_succ_self _))
    intro all k
    exact (atCut_iff fixed0 g ok).mpr (fun q early => Nat.lt_of_le_of_lt (all q) early)
  refine ⟨faithful,tab,answer,fun _ _ => atCut_iff fixed0 g ok,all,?_,
    fun a b => Channel.Port.fieldProject a b g ok fixed0.apart,
    fun _ _ _ _ a b => ⟨addresses faithful.full fixed0.apart a b,delegated g ok fixed0.apart a b⟩,
    fun _ _ a => numbers faithful.full a,fun _ seen =>
      Channel.inspect fixed0.base.endpoint fixed0.host faithful.full seen⟩
  intro t
  rw [all t,← rawAll_iff u h.cold p t g ok]
  exact FieldOrder.supplied_iff u h.cold p t g ok

#assert_proof_axioms onGraph
#assert_proof_axioms atCut_iff
#assert_proof_axioms running
#print axioms running
end Q1.Progress.Output.Dispatch.Late.Night.AM
