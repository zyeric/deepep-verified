import AMJoinRemoved
import AMInspectEndWindow
import AMInspectEndWrap

/-! Reuse inside the same augmented execution. All timing
premises of the four reuse links are derived from ticket or merged
indices. The corresponding cut edge first occurs exactly when its
target is live, even if the endpoints are not both shared. -/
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


open W2.Full (Op)
open CommVerify.DeepEP.Normal (Use)
variable {d : D} {Y : Execution (Carrier z p) Nat}
  {x y : Visit v d n}

def Through (z : Supplied u fit h done) (p : Posting v)
    (Y : Execution (Carrier z p) Nat) (x y : Visit v d n) (l r : Op) :=
  Y.cause (node z p x l) (node z p y r) ∧
    ∀ k, (maskX Y (Live z p k)).cause (node z p x l) (node z p y r) ↔ r.tick y.clock < k

theorem throughNode (fixed0 : OnGraph z) (un : Unified z p F Y)
    {l r : Op} (edge : z.source.g.x.cause (l.event z.source x.row) (r.event z.source y.row)) :
    Through z p Y x y l r := by
  have hit : Y.cause (node z p x l) (node z p y r) := (un.actual.physical _ _).mpr edge
  refine ⟨hit,fun k => ?_⟩
  rw [← nodeGate fixed0 p y r k]
  exact ⟨fun cause => cause.2.1,fun live => ⟨un.past k _ _ hit live,live,hit⟩⟩

structure Reused (z : Supplied u fit h done) (p : Posting v)
    (Y : Execution (Carrier z p) Nat) (x y : Visit v d n) : Prop where
  input : x.row.item.point.channel = y.row.item.point.channel →
    x.row.item.source = y.row.item.source → x.row.item.ticket < y.row.item.ticket →
    x.row.item.ticket%4 = y.row.item.ticket%4 →
    x.clock.wait < y.clock.pack ∧ x.row.item.ticket/4 < y.row.item.ticket/4 ∧
      ∀ f, Through z p Y x y .drain (.landing f)
  buffer : EveningC.Owner x.row y.row → x.row.item.point.index < y.row.item.point.index →
    x.clock.wait < y.clock.copy ∧ ∀ f, Through z p Y x y .drain (.fill f)
  peer : EveningC.Owner x.row y.row → x.row.item.point.index < y.row.item.point.index →
    x.row.item.point.index%4 = y.row.item.point.index%4 →
    x.clock.finish < y.clock.copy ∧ x.row.item.point.index/4 < y.row.item.point.index/4 ∧
      ∀ a : Use, Through z p Y x y .finish (.put a)
  tile : EveningC.Owner x.row y.row → x.row.item.point.index < y.row.item.point.index →
    ∀ b, Through z p Y x y (.tile b) (.store b)

theorem reused (fixed0 : OnGraph z) (un : Unified z p F Y)
    (x y : Visit v d n) : Reused z p Y x y := by
  have prov := z.source.provider d
  have links := prov.links
  have ok := z.source.g.ok
  constructor
  · intro ch src lt same
    obtain ⟨before,wrap⟩ := Line.rdmaReuse x.line y.line ch src lt same
    exact ⟨before,wrap,fun f => throughNode fixed0 un
      ((links.reuseInput x.row y.row x.clock y.clock x.line y.line ch src same before f).cause ok)⟩
  · intro own lt
    have before := EveningC.Reuse.stagingLine x.line y.line own.1 own.2 lt
    exact ⟨before,fun f => throughNode fixed0 un
      ((prov.flight.again x.row y.row x.clock y.clock x.line y.line own before f).cause ok)⟩
  · intro own lt same
    have line := x.line
    unfold EveningC.At at line
    rw [own.2] at line
    obtain ⟨before,wrap⟩ := Line.nvlReuse line y.line own.1 lt same
    exact ⟨before,wrap,fun a => throughNode fixed0 un
      ((links.reusePeer x.row y.row x.clock y.clock x.line y.line own same before a.field).cause ok)⟩
  intro own lt b
  exact throughNode fixed0 un ((links.reuseTile x.row y.row own lt b).cause ok)

#assert_proof_axioms throughNode
#assert_proof_axioms reused
#print axioms reused
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
