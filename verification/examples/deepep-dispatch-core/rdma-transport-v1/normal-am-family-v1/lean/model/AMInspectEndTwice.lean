import AMInspectEndDecision
import AMJoinRoute

/-! Both reads in the joined execution have one writer and one
value. The earlier read is already present in the cut immediately
before the copy, while the copy's own load is still absent. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open EveningC.Reuse (Access)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {d c : D} {s : S} {r : R} {j i : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v}
open CommVerify.EventGraph (Execution)
open EveningC (Read)
open Native.Joint (Token Readout)
variable {rel : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
local notation "G" => added z p rel F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

def TwoMasks (z : Supplied u fit h done) (p : Posting v)
    (rel : Event p → Event p → Prop) (F : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x : Checks p) (a : Visit v d n) :=
  let Q := added z p rel F
  let val := Y.readValue (.inr x)
  let copy := node z p a (.load .mask)
  let writer : Carrier z p := .inl (F x)
  F x = (z.source.m d).writer a.row (.rdma .mask) ∧
    Read Q Y (.inr x) writer val ∧ Read Q Y copy writer val ∧
    ∀ k,
      let P := maskP Q (Live z p k)
      let W := maskX Y (Live z p k)
      (Read P W (.inr x) writer val ↔ a.clock.inspect < k) ∧
      (Read P W copy writer val ↔ a.clock.copy < k)

theorem readTwice (good : Whole z p rel X F Y) (fixed0 : OnGraph z)
    (binds : Bound z p F) (run : Running z p rel X) (a : Visit v d n) :
    TwoMasks z p rel F Y (probe a p) a := by
  have wr := writerProbe a fixed0 binds
  have early := checkRead good fixed0 binds run (probe a p)
  have late : Read G Y (node z p a (.load .mask)) (.inl (F (probe a p)))
      (a.word u (.rdma .mask)) := by
    rw [wr]
    exact deviceRead good (readDevice a (.rdma .mask) z.source)
  have value := early.loaded
  rw [← value] at early
  have same := early.stored.symm.trans late.stored
  rw [← same] at late
  refine ⟨wr,early,late,fun k => ?_⟩
  exact ⟨(retained_iff (good.restriction k) early).trans (instant a z p k),
    (retained_iff (good.restriction k) late).trans (nodeGate fixed0 p a (.load .mask) k)⟩

theorem betweenMasks {x : Checks p} {a : Visit v d n}
    (both : TwoMasks z p rel F Y x a) :
    let P := maskP G (Live z p a.clock.copy)
    let W := maskX Y (Live z p a.clock.copy)
    Read P W (.inr x) (.inl (F x)) (Y.readValue (.inr x)) ∧
      ¬ Read P W (node z p a (.load .mask)) (.inl (F x)) (Y.readValue (.inr x)) := by
  obtain ⟨first,second⟩ := both.2.2.2 a.clock.copy
  have ord := a.line.ordered
  exact ⟨first.mpr (by omega),fun rd => Nat.lt_irrefl _ (second.mp rd)⟩

#assert_proof_axioms readTwice
#assert_proof_axioms betweenMasks
#print axioms readTwice
#print axioms betweenMasks
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
