import AMSuffixLift
import AMSpectrum

/-! The clock obligation concerns only observed edges and read
deadlines. The statement allows arbitrary predicates,
including no clocks. The same execution witnesses every calendar. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Issue byCut)
open Cross (Match SamePrefix)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v w : Pair.Trace B} {n m : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider w m} {done : w.Finished m}
    {z : Supplied u fit h done} {cold : v.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i j : Event q} {a b : Event p}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
    {C : (Issue w → Nat) → Prop}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "base" => steps u h.cold q
local notation "prog" => ordered (program new) base
local notation "rel" => edges u cold h.cold n q X
local notation "small" => minimal u cold h.cold n q X
local notation "maskX" => _root_.W2.Mask.execution

def SafeTimes (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (init : w.state 0 = Pair.initial B) (n : Nat) (q : Posting w)
    (X : Execution (Event p) Nat) (C : (Issue w → Nat) → Prop) :=
  ∀ i j : Event q, Recorded u cold init n X i j → RobustFor u init q C i j

structure Test (z : Supplied u fit h done) (n : Nat) (cold : v.state 0 = Pair.initial B)
    (q : Posting w) (X : Execution (Event p) Nat) (C : (Issue w → Nat) → Prop) : Prop where
  deadlines : ∀ t, C t → ByRead q t
  times : SafeTimes u cold h.cold n q X C
  sends : Channel.Contains q z.source (edges u cold h.cold n q X) z.source.g.x.cause

theorem required (data : SamePrefix u cold h.cold n X Y)
    (target : Channel.Joint z q C Y) : Test z n cold q X C := by
  refine ⟨target.deadlines,?_,?_⟩
  · intro i j hit t mem
    have edge := hit.forced data
    obtain ⟨a,b,l,r,_⟩ := hit
    exact (target.running.calendar t).mp (target.clocks t mem) i j l.right.1 r.right.1 edge
  intro i j e f a b path
  exact target.forward _ _ _ _ a b (below data target.running.exactRun.full.valid path)

theorem enough (given : GraphLift z n cold X Y) (test : Test z n cold q X C) :
    Channel.Joint z q C small := by
  have run := (rebuild given).graph
  refine ⟨run,fun _ _ _ _ a b path => test.sends _ _ _ _ a b path,?_⟩
  intro t mem
  apply (run.calendar t).mpr
  intro i j _ _ path
  change Chain rel i j at path
  apply path.coarse (s := raw u.bytes h.cold q t)
  rintro x y (step|hit)
  · exact coarseLinks u.bytes h.cold q t (test.deadlines t mem) x y (inLinks u h.cold q x y step)
  exact test.times x y hit t mem

theorem same_iff (given : GraphLift z n cold X Y) :
    (∃ Z : Execution (Event q) Nat, SamePrefix u cold h.cold n X Z ∧ Channel.Joint z q C Z) ↔
      Test z n cold q X C :=
  ⟨fun ⟨_,data,target⟩ => required data target,
    fun test => ⟨_,(rebuild given).original.original,enough given test⟩⟩

theorem joint_iff (given : GraphLift z n cold X Y) :
    (∃ Z : Execution (Event q) Nat, GraphLift z n cold X Z ∧ Channel.Joint z q C Z) ↔
      Test z n cold q X C :=
  ⟨fun ⟨_,pair,target⟩ => required pair.original.original target,
    fun test => ⟨_,rebuild given,enough given test⟩⟩

theorem unclocked_iff (given : GraphLift z n cold X Y) :
    (∃ Z : Execution (Event q) Nat, GraphLift z n cold X Z ∧ Channel.Agrees z q Z) ↔
      Channel.Contains q z.source rel z.source.g.x.cause := by
  constructor
  · rintro ⟨Z,pair,fwd⟩ i j e f a b path
    exact fwd _ _ _ _ a b (below pair.original.original pair.original.run.valid path)
  intro sent
  exact ⟨_,rebuild given,fun _ _ _ _ a b path => sent _ _ _ _ a b path⟩

#assert_proof_axioms required
#assert_proof_axioms enough
#assert_proof_axioms same_iff
#assert_proof_axioms joint_iff
#assert_proof_axioms unclocked_iff
#print axioms joint_iff
#print axioms unclocked_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
