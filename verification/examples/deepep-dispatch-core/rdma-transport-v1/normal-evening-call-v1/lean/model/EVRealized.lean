import EVGrant

/-! One joined witness for finite and full logical executions, including
every admissible extra order. Existence at every cut is constructive via
the field-order least execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue byCut prefixAt label uniqueLabel)
open Q1.Progress.Evening (Provider)
open EveningC.SerialCut (program)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
set_option maxRecDepth 65536
set_option maxHeartbeats 38000000

variable {B : Launch} {v w : Pair.Trace B} {m n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {cold : v.state 0 = Pair.initial B} {p : Posting v} {q a : Posting w}
    {H : Checks a → z.source.g.E} {Y : Execution (Carrier z a) Nat}
    {X : Execution (Event p) Nat} {T : Execution (Event q) Nat}
    {i j : Event p} {e f : Carrier z a}

local notation "src0" => _root_.W2.Stream.trace u.bytes cold p
local notation "dst0" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "graph0" => added z a (Join.guarded u h.cold a m) H
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

structure Realized (z : Supplied u fit h done) (a : Posting w)
    (H : Checks a → z.source.g.E) (Y : Execution (Carrier z a) Nat) :
    Prop extends Shared z a H Y where
  rows : Rows z a H Y
  ledger : Tickets z a H Y
  transferred : ∀ v : Pair.Trace B, ∀ cold : v.state 0 = Pair.initial B,
    ∀ n, ∀ p : Posting v, ∀ q : Posting w,
    ∀ X : Execution (Event p) Nat, ∀ T : Execution (Event q) Nat,
    GraphLift z n cold X T → ∀ k, k ≤ n → Physical z a H Y cold k X
  leastAt : ∀ p : Posting w,
    let s := _root_.W2.Stream.trace u.bytes h.cold p
    let X := least s (steps u h.cold p)
    Consistent (ordered (program s) (steps u h.cold p)) X ∧
      ∀ k, Physical z a H Y h.cold k X
  finite : ∀ p : Posting w, ∀ n R, ∀ X : Execution (Event p) Nat,
    let s := _root_.W2.Stream.trace u.bytes h.cold p
    BuildsAt u h.cold p n R → Consistent (maskP (ordered (program s) R) (byCut s n)) X →
      Fragment u h.cold n X ∧ ∀ k, k ≤ n → Physical z a H Y h.cold k X
  full : ∀ p : Posting w, ∀ R, ∀ X : Execution (Event p) Nat,
    let s := _root_.W2.Stream.trace u.bytes h.cold p
    Builds u h.cold p R → Consistent (ordered (program s) R) X →
      LocalRun u h.cold R X ∧ Results u h.cold p R X ∧ Returns z X ∧
      ∀ k, Physical z a H Y h.cold k X

theorem realize (s0 : Shared z a H Y) : Realized z a H Y := by
  have fixed0 := s0.strength.fixed
  have g := s0.recorded
  refine ⟨s0,rows fixed0 g,tickets s0,?_,?_,?_,?_⟩
  · intro v cold n p q X T image k le
    exact physical s0 (link g image) le
  · intro p s X
    exact ⟨(FieldOrder.canonical u h.cold p).1.valid,
      fun k => physical s0 ((s0.original k p).2.chosen k (Nat.le_refl k)) (Nat.le_refl k)⟩
  · intro p n R X s build ok
    obtain ⟨part,T,lift⟩ := (s0.original n p).2.fragment n (Nat.le_refl _) R X build ok
    exact ⟨part,fun _ le => physical s0 lift le⟩
  intro p R X s build ok
  have view0 := g.every p R X build ok
  obtain ⟨run0,results,_⟩ := (s0.original 0 p).2.complete R X build ok
  refine ⟨run0,results,view0.original.terminal,?_⟩
  intro k
  obtain ⟨_,_,T,lift,_⟩ := (s0.original k p).2.complete R X build ok
  exact physical s0 lift (Nat.le_refl _)

theorem realized_iff (strong : Strength z) :
    Realized z a H Y ↔ BasisGraph z a H Y :=
  ⟨fun r => r.recorded.toBasisGraph,fun b => realize ((shared_iff strong).mpr b)⟩

#assert_proof_axioms realize
#assert_proof_axioms realized_iff
#print axioms realize
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
