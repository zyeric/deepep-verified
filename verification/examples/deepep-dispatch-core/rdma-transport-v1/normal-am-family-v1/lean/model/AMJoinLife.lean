import AMJoinViews
import AMInspectEndTwice

/-! A lifecycle starts at the matching inspection and continues
through all six actual controls to the receiver's finish. The load
field and the payload copied through the buffer are independent. -/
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
local notation "model0" => W2.Rise.model u fit h done
local notation "strict0" => guarded u h.cold p n

structure Life (z : Supplied u fit h done) (p : Posting v) (F : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d n) : Prop where
  reads : TwoMasks z p (guarded u h.cold p n) F Y (probe x p) x
  dates : ∀ op k, Live z p k (node z p x op) ↔ Op.tick x.clock op < k
  job :
    let w := z.source.w d
    let job := w.job x.row
    job.copy.ordinal = x.row.item.point.index ∧ job.copy.bytes = 1584 ∧
      job.covers 0 .full = true ∧ job.covers 0 .read = true ∧
      ∀ a, w.tag ((operation a).event z.source x.row) = some (EveningC.group x.row)
  route : ∀ f a,
    let N := node z p x
    let Q := Y.cause
    Q (.inr (probe x p)) (N (.load f)) ∧
    Q (N (.load f)) (N (.fill f)) ∧ Q (N (.fill f)) (N .ready) ∧
    Q (N .ready) (N .fire) ∧ Q (N .fire) (N (.pull (Use.field a))) ∧
    Q (N (.pull a.field)) (N (.put a)) ∧ Q (N (.put a)) (N .drain) ∧
    Q (N .drain) (N .publish) ∧ Q (N .publish) (N .consume) ∧
    Q (N .consume) (N (.slot a)) ∧ Q (N (.slot a)) (N .finish)
  outputs : ∀ f,
    let host := DHost.sample (z.observers.host d) x.row f
    let dev := queueRead z x.row f
    let out := (z.source.m d).writer x.row (.output f)
    let value := x.word u (.output f)
    host ≠ dev ∧ ∀ k,
      let P := maskP (added z p (guarded u h.cold p n) F) (Live z p k)
      let W := maskX Y (Live z p k)
      (EveningC.Read P W (.inl host) (.inl out) value ↔ n ≤ k) ∧
      (EveningC.Read P W (.inl dev) (.inl out) value ↔ n ≤ k)

theorem life (main : Endpoint model0)
    {F : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (binds : Bound model0 p F) (joint : Whole model0 p strict0 X F Y)
    (run : Running model0 p strict0 X) (x : Visit v d n) : Life model0 p F Y x :=
  ⟨readTwice joint (onGraph main) binds run x,nodeGate (onGraph main) p x,
    fullJob u fit h done x,cycleAt x joint (fullRoute x main),atOutputs joint (onGraph main) x⟩

theorem Life.beforeFinish (a : Visit v d n) (proof : Life z p F Y a)
    (ok : Consistent (added z p strict0 F) Y) (k : Nat) :
    (maskX Y (Live z p k)).cause (.inr (probe a p)) (node z p a .finish) ↔ a.clock.finish < k := by
  refine ⟨fun edge => (proof.dates .finish k).mp edge.2.1,?_⟩
  intro done0
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := proof.route .mask (.mask 0)
  have ord := a.line.ordered
  refine ⟨(instant a z p k).mpr (by omega),(proof.dates .finish k).mpr done0,?_⟩
  exact ok.causeTrans a1 (ok.causeTrans a2 (ok.causeTrans a3 (ok.causeTrans a4
    (ok.causeTrans a5 (ok.causeTrans a6 (ok.causeTrans a7 (ok.causeTrans a8
      (ok.causeTrans a9 (ok.causeTrans a10 a11)))))))))

#assert_proof_axioms life
#assert_proof_axioms Life.beforeFinish
#print axioms Life.beforeFinish
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
