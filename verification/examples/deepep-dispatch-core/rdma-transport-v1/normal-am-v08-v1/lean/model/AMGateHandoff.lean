import AMGateComplete
import AMSuffixCanonical

/-! Handoff to one chosen continuation. The receiving graph, posting
and least execution do not change with the observation cut. A second
interface tests an arbitrary original execution and quantifies over
all possible receiving executions with the prescribed clocks. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder FieldOrder.Crossing FieldOrder.Crossing.Suffix
set_option maxRecDepth 65536
set_option maxHeartbeats 33000000

variable {B : Launch} {v w : Pair.Trace B} {n m : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider w m} {done : w.Finished m}
    {z : Supplied u fit h done} {cold : v.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w}

def TestSuffix (z : Supplied u fit h done) (k : Nat) (cold : v.state 0 = Pair.initial B)
    (q : Posting w) (X : Execution (Event p) Nat) :=
  (Possible z k cold q X ↔ ProjectsAll z k cold q X ∧ NextWrite z k cold q X) ∧
  ∀ C : (Issue w → Nat) → Prop,
    (∃ Y : Execution (Event q) Nat, GraphLift z k cold X Y ∧ Channel.Joint z q C Y) ↔
      ProjectsAll z k cold q X ∧ NextWrite z k cold q X ∧
        (∀ t, C t → ByRead q t) ∧ SafeTimes u cold h.cold k q X C

structure Handoff (z : Supplied u fit h done) (n : Nat) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (q : Posting w) : Prop extends GraphTransfers z n cold p q where
  both :
    let X := least (_root_.W2.Stream.trace u.bytes cold p) (steps u cold p)
    let Y := least (_root_.W2.Stream.trace u.bytes h.cold q) (steps u h.cold q)
    (∀ k, k ≤ n → GraphLift z k cold X Y) ∧
      ∀ D, Channel.Joint z q D Y ↔ ∀ t, D t → ByRead q t
  arbitrary : ∀ k, k ≤ n → ∀ R X,
    let old := _root_.W2.Stream.trace u.bytes cold p
    let P := ordered (program old) R
    (Builds u cold p R → Consistent P X → TestSuffix z k cold q X) ∧
    (BuildsAt u cold p k R → Consistent (_root_.W2.Mask.program P (byCut old k)) X →
      TestSuffix z k cold q X)

theorem handoff (tr : GraphTransfers z n cold p q) : Handoff z n cold p q := by
  refine ⟨tr,everyCut tr,?_⟩
  intro k le R X old P
  constructor
  · intro g ok
    exact ⟨(Suffix.full_iff (C := ByRead q) tr le g ok).1,
      fun _ => (Suffix.full_iff tr le g ok).2⟩
  intro g ok
  exact ⟨(Suffix.finite_iff (C := ByRead q) tr le g ok).1,
    fun _ => (Suffix.finite_iff tr le g ok).2⟩

#assert_proof_axioms handoff
#print axioms handoff
end Q1.Progress.Output.Dispatch.Late.Night.AM
