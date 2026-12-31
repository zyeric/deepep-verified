import AMJoinTotal

/-! Seven actual tickets. The original execution with the reverse
whole-buffer edge still has all of its read data and result on the
one graph, but no joint extension can keep that extra cause. -/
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

open Independent (good fits)
open _root_.W2.Stream (Ended)
local notation "shared0" => Independent.payload
local notation "p0" => Posting.now good

theorem noWhole {d : D} (a : Visit v d n) (fixed0 : OnGraph z) (p : Posting v) :
    let T := twoFields u h.cold p
    let X := gapReverse u h.cold p a.issue 7 8
    Running z p T X ∧ ¬ ∃ F Y, Whole z p T X F Y := by
  intro T Z0
  have failed := fenceGap a fixed0 p
  refine ⟨failed.2.2.1,?_⟩
  rintro ⟨F,Y,joint⟩
  have no := (failed.2.2.2.2.2 Issue.start n failed.2.2.2.2.1).2.1
  exact no (fun i j e f l r le lf cause =>
    ⟨le,lf,(joint.required i j e f l r).mp cause.2.2⟩)

theorem seven :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model shared0 fits h first.1
      JoinedGraph z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ H Y, Unified z p0 H Y ∧
      ∃ j, ∃ e : Ended good, e.last < m ∧ e.issue.d = 0 ∧ e.issue.r = 1 ∧
        e.issue.item.key Independent.B = (0,6) ∧ e.dest = (0,1,j) ∧
        ∃ a : Visit good e.issue.d m, a.endAt = e ∧ Life z p0 H Y a ∧
          (∀ k, (maskX Y (Live z p0 k)).cause (.inr (probe a p0)) (node z p0 a .finish) ↔
            a.clock.finish < k) ∧
          ∀ p : Posting good,
            let T := twoFields shared0 h.cold p
            let X := gapReverse shared0 h.cold p a.issue 7 8
            let L := least (_root_.W2.Stream.trace Independent.payload.bytes h.cold p)
              (steps shared0 h.cold p)
            View z p0 H Y p (steps shared0 h.cold p) L ∧
            Cell L m 0 1 0 6 j (.x 7) 26 ∧
            View z p0 H Y p T X ∧ Seven.Queries m X ∧
            (¬ ∃ F W, Whole z p T X F W) ∧ Separation shared0 h.cold p e := by
  obtain ⟨m,prov,first,full,accept,answer,j,e,lt,d,r,key,dest,a,eq,all⟩ := Seven.mappedClient
  have main := graph full.fixed.base.endpoint
  obtain ⟨H,Y,united⟩ := independent main
  have row := united.visits _ a
  refine ⟨m,prov,first,main,accept,answer,H,Y,united,j,e,lt,d,r,key,dest,a,eq,row,
    Life.beforeFinish a row united.actual.valid,?_⟩
  intro p T X L
  obtain ⟨left,_,cell,sep,_,query,_⟩ := all p
  obtain ⟨right,bad⟩ := noWhole a full.fixed p
  exact ⟨united.every p _ L (FieldOrder.self _ _ p) left.exactRun.full.valid,cell,
    united.every p T X (maxWorksF _ _ p).1 right.exactRun.full.valid,query,bad,sep⟩

#assert_proof_axioms noWhole
#assert_proof_axioms seven
#print axioms seven
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
