import AMSuffixTransfers
import AMStrength

/-! For the original field least execution the least extension is
exactly the ordinary field least on the new trace. One such pair
works simultaneously at all retained cuts and for every deadline. -/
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

local notation "origSteps" => steps u cold p
local notation "X₀" => least old origSteps
local notation "Y₀" => least new base

theorem ordinary (data : SamePrefix u cold h.cold n X₀ Y) :
    minimal u cold h.cold n q X₀ = Y₀ := by
  have order : Chain (edges u cold h.cold n q X₀) = Chain base := by
    funext i j
    apply propext
    constructor
    · intro path
      induction path with
      | edge edge =>
        rcases edge with step|⟨a,b,l,r,prior⟩
        · exact .edge step
        exact (chainAcross data l r).mp prior
      | join _ _ left right => exact .join left right
    exact fun path => path.enlarge (fun _ _ edge => .inl edge)
  exact congrArg (recause (EveningC.SerialCut.execution new)) order

theorem everyCut (t : GraphTransfers z n cold p q) :
    (∀ k, k ≤ n → GraphLift z k cold X₀ Y₀) ∧
      (∀ D, Channel.Joint z q D Y₀ ↔ ∀ tick, D tick → ByRead q tick) := by
  have atK (k) (le : k ≤ n) : GraphLift z k cold X₀ Y₀ := by
    obtain ⟨_,given⟩ := startFull t le (FieldOrder.self u cold p) (canonical u cold p).1.valid
    rw [← ordinary (h := h) given.original.original]
    exact rebuild given
  have pair := atK n (Nat.le_refl _)
  have target := AM.directLeast q pair.fixed
  refine ⟨atK,fun D => ⟨Channel.Joint.deadlines,?_⟩⟩
  intro bound
  refine ⟨pair.graph,?_,fun tick mem => (target.2.1 tick).mpr (bound tick mem)⟩
  exact fun _ _ _ _ l r path =>
    Channel.chainDevice done (pair.fixed.images q) pair.fixed.apart l r path

theorem always (t : GraphTransfers z n cold p q) (le : k ≤ n) :
    Possible z k cold q X₀ ∧
      (∀ tick, ByRead q tick → (∀ d, MatchedCut z q tick base Y₀ d) ∧
        CalendarAt u h.cold tick base Y₀) := by
  obtain ⟨atK,time⟩ := everyCut t
  have given := atK k le
  have target := (time (ByRead q)).mpr (fun _ hit => hit)
  exact ⟨⟨_,given.original.original,given.original.run.valid,target.forward⟩,target.clocks⟩

#assert_proof_axioms ordinary
#assert_proof_axioms everyCut
#assert_proof_axioms always
#print axioms everyCut
#print axioms always
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
