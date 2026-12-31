import AMJoinProduct

/-! Fix a single writer map and a least joined witness before
all postings, candidate executions, inspection masks and cuts.
The arbitrary-order family and strongest possible common comparison
are explicit consequences of the same supplied endpoint. -/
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


local notation "model0" => W2.Rise.model u fit h done
structure BasisGraph (z : Supplied u fit h done) (q : Posting v) (H : Checks q → z.source.g.E)
    (Y : Execution (Carrier z q) Nat) : Prop extends Unified z q H Y where
  lower : Minimum z q H Y
  sync : ∀ p R X, Running z p R X → Synchronized z p R X ∧
    ∀ t, let s := _root_.W2.Stream.trace u.bytes h.cold p
         let P := ordered (EveningC.SerialCut.program s) R
         (∀ k l, Consistent (maskP P (meet z p t k l)) (maskX X (meet z p t k l)) ↔
           ∀ e : _root_.W2.Stream.Ended v, e.last < min k l → t e.issue < k) ∧
         ((∀ k l, Past (maskX X (active s)) (meet z p t k l)) ↔
           Closed z p X ∧ NoBack (raw u.bytes h.cold p t) X)
  reuse : ∀ d, ∀ x y : Visit v d n, Reused z q Y x y
  checks : ∀ x, ∃ d c s r j t send land i close report pack,
    CheckRecord z q (guarded u h.cold q n) (witness z q) H Y x d c s r j t send land i close report ∧
    InspectionWindow z q (witness z q) H x d c s j t pack land i ∧
    ∃ r' a, SharedProbe z q (guarded u h.cold q n) (witness z q) H Y x d c s j t send land r' a
  wholeFamily : ∀ D : Requests v,
    (∀ p R X, D p R X → Mirror z q (guarded u h.cold q n) H Y p R X) ↔
      ∀ p R X, D p R X → Running z p R X ∧ SameActive u h.cold X (witness z p)
  selected : ∀ U, Variation z q H U (pick z U) (combined z q (pick z U) H)
  demand : ∀ R, Enforces z q R ↔ Acyclic R ∧ Builds u h.cold q R ∧
    ∀ i j, Decision q n i j → Chain R i j
  within : ∀ R, (∀ i j, R i j → closure z q i j) →
    (Enforces z q R ↔ Builds u h.cold q R ∧ ∀ i j, Decision q n i j → R i j)
  obstruction : (∃ W, ∀ p X, Eligible z p X → AllCuts z q W X) ↔ EmptyRows v n

theorem realize (main : Endpoint model0) (q : Posting v) :
    ∃ H, ∃ Y, BasisGraph model0 q H Y := by
  have fixed0 := onGraph main
  obtain ⟨H,binds,uniq⟩ := bind fixed0 q
  have key := witnessRun main q
  have match0 := reflects main q
  have joined0 := whole fixed0 binds key match0
  let Y := combined model0 q (witness model0 q) H
  have un : Unified model0 q H Y :=
    ⟨binds,uniq,key,joined0,
    fun k => (past_iff fixed0 H key match0).mpr (witnessClosed main q k),
    full_iff fixed0 q,fun _ _ => nested fixed0 _ _ H,
    everyCheck joined0 fixed0 binds key,fun _ => life main binds joined0 key,fun _ _ => points main q,
    fun _ x a => pointOther main q x a _ H,fun _ _ => sharp main,
    fun _ _ _ g ok => view fixed0 binds key joined0 g ok,
    fun _ _ binds' _ _ run => ⟨lift_iff fixed0 binds' run,closed_iff fixed0 binds' run⟩⟩
  refine ⟨H,Y,un,minimum fixed0 binds,
    fun _ _ _ run => ⟨synchronize fixed0 run,fun t => ⟨meet_iff t fixed0 run,meetPast_iff t fixed0⟩⟩,
    fun _ => reused fixed0 un,?_,maximal fixed0 un,
    variation main binds,fun _ => enforce_iff fixed0,fun _ => contained_iff main,universal_iff main q⟩
  intro x
  obtain ⟨d,c,s,r,j,t,send,land,i,close,report,rec0⟩ := un.records x
  obtain ⟨pack,window⟩ := maskTransit joined0 fixed0 binds key rec0
  exact ⟨d,c,s,r,j,t,send,land,i,close,report,pack,rec0,window,selectedPeer joined0 fixed0 binds key rec0⟩

structure Strength (z : Supplied u fit h done) : Prop extends JoinedGraph z where
  allGraphs : ∀ q, ∃ H Y, BasisGraph z q H Y
  arbitrary : ∀ q H, Bound z q H → ∀ A T, Running z q A T → ∀ D : Requests v,
    ServesAll z q A T H D ↔ Realizes z q z.source.g.x.cause T ∧ Closed z q T ∧
      ∀ p R X, D p R X → Running z p R X ∧ Aligned u h.cold X T

theorem strengthen (main : Endpoint model0) : Strength model0 :=
  ⟨graph main,realize main,fun _ _ binds _ _ anchor => family_iff (onGraph main) binds anchor⟩

theorem fixedFirst (s : Strength z) :
    ∃ H Y, BasisGraph z (Posting.now v) H Y := s.allGraphs _

#assert_proof_axioms realize
#assert_proof_axioms strengthen
#assert_proof_axioms fixedFirst
#print axioms fixedFirst
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
