import AMJoinLife
import AMInspectEndAll
import AMGateTotal
import AMGapBound

/-! One fixed augmented graph and execution even across posting
records. The comparison with an arbitrary original X preserves the
original read data and required order, including the cut tests.
Full preservation of additional causes has its own exact criterion. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue active byCut)
open _root_.W2.Mask (Backed Past exactRestriction)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {i j : Event p} {a b : Carrier z p}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "obs" => raw u.bytes h.cold p Issue.start
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "G" => added z p R F
local notation "Z" => combined z p X F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

structure Unified (z : Supplied u fit h done) (q : Posting v) (H : Checks q → z.source.g.E)
    (Y : Execution (Carrier z q) Nat) : Prop where
  binds : Bound z q H
  unique : ∀ J, Bound z q J → J = H
  run : Running z q (guarded u h.cold q n) (witness z q)
  actual : Whole z q (guarded u h.cold q n) (witness z q) H Y
  past : ∀ k, Past Y (Live z q k)
  full : ∀ k, (∀ e, Live z q k e) ↔ n ≤ k
  nested : ∀ k l, k ≤ l →
    let P := added z q (guarded u h.cold q n) H
    let A := Live z q k
    let B := Live z q l
    maskP (maskP P B) A = maskP P A ∧ maskX (maskX Y B) A = maskX Y A
  records : ∀ x, ∃ d c s r j t send land i close report,
    CheckRecord z q (guarded u h.cold q n) (witness z q) H Y x d c s r j t send land i close report
  visits : ∀ d, ∀ x : Visit v d n, Life z q H Y x
  names : ∀ d d', ∀ x : Visit v d n, ∀ y : Visit v d' n, ∀ a b,
    node z q x (operation a) = node z q y (operation b) ↔
      EveningC.group x.row = EveningC.group y.row ∧ a = b
  controls : ∀ d, ∀ x : Visit v d n, ∀ a,
    (added z q (guarded u h.cold q n) H).access (node z q x (operation a)) = .other ∧
      ¬ ∃ i, Match z q i (node z q x (operation a))
  calendars : ∀ p C, Joint z p C (witness z p) ↔ ∀ t, C t → ByRead p t ∧ GateTest v n t
  every : ∀ p R X, Builds u h.cold p R →
    Consistent (ordered (EveningC.SerialCut.program (_root_.W2.Stream.trace u.bytes h.cold p)) R) X →
    View z q H Y p R X
  individual : ∀ p F, Bound z p F → ∀ R X, Running z p R X →
    ((∃ Y, Whole z p R X F Y) ↔ Realizes z p z.source.g.x.cause X) ∧
    ((∃ Y, Whole z p R X F Y ∧ ∀ k, Past Y (Live z p k)) ↔
      Realizes z p z.source.g.x.cause X ∧ Closed z p X)

local notation "model0" => W2.Rise.model u fit h done

theorem assemble (main : Endpoint model0) (q : Posting v) :
    ∃ H, ∃ Y, Unified model0 q H Y := by
  have fixed0 := onGraph main
  obtain ⟨H,binds,uniq⟩ := bind fixed0 q
  have key := witnessRun main q
  have match0 := reflects main q
  have joined0 := whole fixed0 binds key match0
  exact ⟨H,_,binds,uniq,key,joined0,
    fun k => (past_iff fixed0 H key match0).mpr (witnessClosed main q k),
    full_iff fixed0 q,fun _ _ => nested fixed0 _ _ H,
    everyCheck joined0 fixed0 binds key,fun _ => life main binds joined0 key,fun _ _ => points main q,
    fun _ x a => pointOther main q x a _ H,fun _ _ => sharp main,
    fun _ _ _ g ok => view fixed0 binds key joined0 g ok,
    fun _ _ binds' _ _ run => ⟨lift_iff fixed0 binds' run,closed_iff fixed0 binds' run⟩⟩

structure JoinedGraph (z : Supplied u fit h done) : Prop extends TimedGraph z where
  united : ∀ q, ∃ H, ∃ Y, Unified z q H Y

theorem graph (main : Endpoint model0) : JoinedGraph model0 :=
  ⟨timedGraph main,assemble main⟩

theorem independent (main : JoinedGraph z) :
    ∃ H, ∃ Y, Unified z (Posting.now v) H Y := main.united _

#assert_proof_axioms assemble
#assert_proof_axioms graph
#assert_proof_axioms independent
#print axioms independent
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
