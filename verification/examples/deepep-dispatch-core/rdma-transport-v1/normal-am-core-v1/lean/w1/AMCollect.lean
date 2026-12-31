import AMStrength
import AMFetchRebase

/-! A materialized interface with z outside every posting, relation,
execution, cut and field quantifier. The separate presence of a
nonempty class guards the universal claims against vacuity. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Posting Issue Ended byCut)
open EveningC.SerialCut (program)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} {z : Supplied u fit h done}

structure EveryPosting (z : Supplied u fit h done) (p : Posting v) : Prop where
  global : ∀ R X, Builds u h.cold p R →
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes h.cold p)) R) X → Running z p R X
  minimal :
    let s := _root_.W2.Stream.trace u.bytes h.cold p
    let T := steps u h.cold p
    let X := least s T
    Running z p T X ∧
    (∀ t, ((∀ k, MatchedCut z p t T X k) ∧ CalendarAt u h.cold t T X) ↔ ByRead p t) ∧
    (∀ t k, Channel.Carries z p X t k) ∧
    ∀ R Y, Builds u h.cold p R → Consistent (ordered (program s) R) Y →
      ∀ i j, X.cause i j → Y.cause i j
  each : ∀ t k R Y, ByRead p t → CutBuilds u h.cold p t R k →
    let w := byCut (raw u.bytes h.cold p t) k
    let P := maskP (ordered (program (_root_.W2.Stream.trace u.bytes h.cold p)) R) w
    Consistent P Y →
      Cell Y k = Visible z k ∧
      (∀ i, P.access i = .read → Channel.CoveredRead z k Y i) ∧
      ∀ q : Ended v, q.last < k → ∀ f, FieldOrder.Result u p P Y q f
  forced : ∀ i j e f, Channel.Image p z.source i e → Channel.Image p z.source j f →
    let P := ordered (program (_root_.W2.Stream.trace u.bytes h.cold p)) (steps u h.cold p)
    (Forced p P i j → z.source.g.x.cause e f) ∧
    ∀ t k, ByRead p t →
      let w := byCut (raw u.bytes h.cold p t) k
      let L := W2.Full.prefixAt z k
      w j → L f → Forced p (maskP P w) i j → (maskX z.source.g.x L).cause e f
  orders : ∀ C R, Delivers z p C R ↔ Acyclic R ∧
    ∀ i j, envelopeF u h.cold p C i j → Chain R i j
  joint : ∀ C, (∃ R, Delivers z p C R) ↔ (∀ t, C t → ByRead p t) ∧ Compatible u h.cold p C
  two : Delivers z p (MaxWindow u h.cold p) (twoFields u h.cold p)
  delay : Delivers z p (MaxStrict u h.cold p) (twoFields u h.cold p)
  timing : ∀ a : Channel.Port v n, ∀ t k, Channel.Port.Gates z p t a k
  fence : ∀ d, ∀ a : Channel.Visit v d n, Channel.FenceGap z p a

theorem everyPosting (fixed0 : OnGraph z) (p : Posting v) : EveryPosting z p := by
  refine ⟨fun _ _ g ok => running fixed0 g ok,directLeast p fixed0,?_,?_,
    fun C _ => exactOrder p C fixed0,fun C => possible p C fixed0,
    (delivers_iff p _ fixed0).mpr (maxWorksF u h.cold p),
    (delivers_iff p _ fixed0).mpr (maxStrictWorksF u h.cold p),
    fun a t k => a.gates z p t fixed0.base.endpoint fixed0.host k,
    fun _ a => Channel.fenceGap a fixed0 p⟩
  · intro t k R Y bound g w P ok
    exact cutByItself p fixed0 t bound g Y ok
  intro i j e f a b P
  refine ⟨fun all => Channel.chainDevice done (fixed0.images p) fixed0.apart a b
    ((allCause u h.cold p).mp all),?_⟩
  intro t k bound w L i0 f0 forced0
  exact Channel.forcedAt fixed0.base.endpoint (fixed0.images p) fixed0.apart bound a b i0 f0 forced0

structure Mapped (z : Supplied u fit h done) : Prop where
  fixed : OnGraph z
  postings : ∀ p : Posting v, EveryPosting z p
  sampling : ∀ d, ∀ a : Channel.Visit v d n, ∀ f : F,
    let out := (z.source.m d).writer a.row (.output f)
    let dev := Channel.queueRead z a.row f
    let host := DHost.sample (z.observers.host d) a.row f
    let value := a.word u (.output f)
    host ≠ dev ∧ (z.source.m d).read a.row (.output f) = host ∧
    ∀ k, (Channel.DeviceSample z k dev out value ↔ n ≤ k) ∧
      (Channel.DeviceSample z k host out value ↔ n ≤ k) ∧
      ∀ p R X, Running z p R X →
        (Channel.StreamSample u h.cold R X k a f value ↔ a.clock.finish < k)

theorem mapped (fixed0 : OnGraph z) : Mapped z := by
  refine ⟨fixed0,everyPosting fixed0,?_⟩
  intro d a f out dev host value
  refine ⟨(Channel.queueNames z a.row f).1,fixed0.host d a.row f,?_⟩
  intro k
  have seen := Channel.fetchSamples fixed0.ends fixed0.base.endpoint fixed0.host a f k
  exact ⟨seen.1,seen.2.1,fun _ _ _ good =>
    Channel.logicalSample u h.cold good.exactRun.full a f k⟩

theorem canonicalMapped (main : Endpoint (W2.Rise.model u fit h done)) :
    Mapped (W2.Rise.model u fit h done) := mapped (onGraph main)

#assert_proof_axioms everyPosting
#assert_proof_axioms mapped
#assert_proof_axioms canonicalMapped
#print axioms canonicalMapped
end Q1.Progress.Output.Dispatch.Late.Night.AM
