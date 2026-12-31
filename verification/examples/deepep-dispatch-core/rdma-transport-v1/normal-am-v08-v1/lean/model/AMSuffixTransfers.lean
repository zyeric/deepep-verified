import AMSuffixCriterion

/-! Use the bound on the cut from GraphTransfers. Supply either a
whole original execution or an independent finite one. Neither test
assumes an extension was provided by the caller. -/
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

variable {k : Nat} {R : Event p → Event p → Prop}
local notation "maskP" => _root_.W2.Mask.program
local notation "orig" => ordered (program old) R
local notation "frag" => maskP orig (byCut old k)

def Possible (z : Supplied u fit h done) (n : Nat) (cold : v.state 0 = Pair.initial B)
    (q : Posting w) (X : Execution (Event p) Nat) :=
  ∃ Z : Execution (Event q) Nat, SamePrefix u cold h.cold n X Z ∧
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes h.cold q)) (steps u h.cold q)) Z ∧
    Channel.Agrees z q Z

theorem possible_iff (given : GraphLift z n cold X Y) :
    Possible z n cold q X ↔ ProjectsAll z n cold q X ∧ NextWrite z n cold q X := by
  constructor
  · rintro ⟨Z,data,ok,fwd⟩
    apply (local_iff given).mp
    exact fun _ _ _ _ l r path => fwd _ _ _ _ l r (below data ok path)
  intro good
  obtain ⟨Z,pair,fwd⟩ := (agrees_iff given).mpr good
  exact ⟨Z,pair.original.original,pair.original.run.valid,fwd⟩

theorem startFull (t : GraphTransfers z n cold p q) (le : k ≤ n)
    (g : Builds u cold p R) (ok : Consistent orig X) :
    ∃ Y : Execution (Event q) Nat, GraphLift z k cold X Y := by
  obtain ⟨_,Y,given⟩ := t.finite k le _ _ (ownCut u cold p k) (whole g ok k)
  have pair := given.original
  refine ⟨Y,Lift.withGraph ?_ given.fixed⟩
  exact ⟨Cross.unmask pair.original,pair.run,pair.results,pair.full,pair.host,pair.stages,
    pair.calendar.trans (Cross.orderMask u cold k X),pair.cells⟩

theorem full_iff (t : GraphTransfers z n cold p q) (le : k ≤ n)
    (g : Builds u cold p R) (ok : Consistent orig X) :
    (Possible z k cold q X ↔ ProjectsAll z k cold q X ∧ NextWrite z k cold q X) ∧
    ((∃ Z : Execution (Event q) Nat, GraphLift z k cold X Z ∧ Channel.Joint z q C Z) ↔
      ProjectsAll z k cold q X ∧ NextWrite z k cold q X ∧
        (∀ t, C t → ByRead q t) ∧ SafeTimes u cold h.cold k q X C) := by
  obtain ⟨_,pair⟩ := startFull t le g ok
  exact ⟨possible_iff pair,criterion pair⟩

theorem finite_iff (t : GraphTransfers z n cold p q) (le : k ≤ n)
    (g : BuildsAt u cold p k R) (ok : Consistent frag X) :
    (Possible z k cold q X ↔ ProjectsAll z k cold q X ∧ NextWrite z k cold q X) ∧
    ((∃ Z : Execution (Event q) Nat, GraphLift z k cold X Z ∧ Channel.Joint z q C Z) ↔
      ProjectsAll z k cold q X ∧ NextWrite z k cold q X ∧
        (∀ t, C t → ByRead q t) ∧ SafeTimes u cold h.cold k q X C) := by
  obtain ⟨_,_,pair⟩ := t.finite k le R X g ok
  exact ⟨possible_iff pair,criterion pair⟩

#assert_proof_axioms possible_iff
#assert_proof_axioms startFull
#assert_proof_axioms full_iff
#assert_proof_axioms finite_iff
#print axioms full_iff
#print axioms finite_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
