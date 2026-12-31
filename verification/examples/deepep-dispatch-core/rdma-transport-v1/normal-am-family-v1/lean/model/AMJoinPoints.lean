import AMJoinRead

/-! The six control events are the actual points of the supplied
cell graph. They are separate from every active memory access and
carry the original group, ordinal and full-wait descriptor. -/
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

open EveningC.Reference (Phase)
open W2.Full (Op)
variable {d d' : D} {x : Visit v d n}
local notation "model0" => W2.Rise.model u fit h done

def node (z : Supplied u fit h done) (p : Posting v) (x : Visit v d n)
    (op : Op) : Carrier z p := .inl (op.event z.source x.row)

def operation : Phase → Op
  | .ready => .ready
  | .fire => .fire
  | .drain => .drain
  | .publish => .publish
  | .consume => .consume
  | .finish => .finish

theorem nodeGate (fixed0 : OnGraph z) (p : Posting v) (x : Visit v d n) (op : Op) (k : Nat) :
    Live z p k (node z p x op) ↔ op.tick x.clock < k :=
  fixed0.base.endpoint.data.timing.family.exactAt _ _
    (.inr ⟨d,x.row,x.clock,x.line,op,rfl,rfl⟩) k

theorem name (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) (x : Visit v d n) (a : Phase) :
    (operation a).event (W2.Rise.model u fit h done).source x.row =
      ⟨true,EveningC.Reference.Event.point d x.row a⟩ := by
  cases a <;> rfl

theorem points (main : Endpoint model0) (p : Posting v)
    (x : Visit v d n) (y : Visit v d' n) (a b : Phase) :
    node model0 p x (operation a) = node model0 p y (operation b) ↔
      EveningC.group x.row = EveningC.group y.row ∧ a = b := by
  have _ := main
  unfold node
  rw [name u fit h done x,name u fit h done y]
  constructor
  · intro eq
    have row : EveningC.Reference.Event.point d x.row a =
        EveningC.Reference.Event.point d' y.row b :=
      eq_of_heq (Sigma.mk.inj (Sum.inl.inj eq)).2
    obtain ⟨rfl,he,ab⟩ := EveningC.Reference.Event.point.inj row
    exact ⟨congrArg EveningC.group (eq_of_heq he),ab⟩
  rintro ⟨group0,rfl⟩
  have same : d = d' := congrArg EveningC.Group.destination group0
  subst d'
  rw [EveningC.group_inj group0]

theorem pointOther (main : Endpoint model0) (p : Posting v) (x : Visit v d n)
    (a : Phase) (R : Event p → Event p → Prop) (F : Checks p → (model0).source.g.E) :
    (added model0 p R F).access (node model0 p x (operation a)) = .other ∧
      ¬ ∃ i, Match model0 p i (node model0 p x (operation a)) := by
  have type0 : (added model0 p R F).access (node model0 p x (operation a)) = .other := by
    cases a <;> rfl
  refine ⟨type0,?_⟩
  rintro ⟨i,hit⟩
  exact ((domain (onGraph main) i).mp ⟨_,hit⟩) ((label R F hit).trans type0)

theorem fullJob (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) (x : Visit v d n) :
    let w := (W2.Rise.model u fit h done).source.w d
    let job := w.job x.row
    job.copy.ordinal = x.row.item.point.index ∧ job.copy.bytes = 1584 ∧
      job.covers 0 .full = true ∧ job.covers 0 .read = true ∧
      ∀ a, w.tag ((operation a).event (W2.Rise.model u fit h done).source x.row) =
        some (EveningC.group x.row) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro a
  cases a <;> rfl

#assert_proof_axioms nodeGate
#assert_proof_axioms name
#assert_proof_axioms points
#assert_proof_axioms pointOther
#assert_proof_axioms fullJob
#print axioms fullJob
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
