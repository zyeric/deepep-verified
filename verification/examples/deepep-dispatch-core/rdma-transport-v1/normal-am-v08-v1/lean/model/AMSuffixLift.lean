import AMSuffixLeast

/-! Replace an arbitrary extension by the least one, keeping the
same original, completion graph, posting, masks and host values. -/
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

theorem rebuild (given : GraphLift z n cold X Y) :
    GraphLift z n cold X small := by
  have pair := given.original
  have data := pair.original
  have main := given.fixed.base.endpoint
  have ok := valid data pair.run.valid
  obtain ⟨good,results⟩ := FieldOrder.run u h.cold q ok
  have eq := viaCells z main.data good.toTables
  have cover : Covers (program new) (small).cause :=
    fun i j loc => (coverage u h.cold q i j loc).causal ok
  refine Lift.withGraph ?_ given.fixed
  refine ⟨matched data pair.run.valid,good,results,eq,returns z main eq,?_,
    good.clock.trans (clock data),?_⟩
  · intro k
    exact mirror z (k := k) (R := restricted base (byCut new k))
      (X := maskX small (byCut new k)) main.data (good.cuts k) (cover.mask (byCut new k))
  intro k le
  have yes := (pair.cells k le).2
  exact ⟨yes.trans (congrFun eq k).symm,yes⟩

theorem leastGraph (given : GraphLift z n cold X Y) :
    GraphLift z n cold X small ∧
      ∀ Z : Execution (Event q) Nat, SamePrefix u cold h.cold n X Z →
        Consistent prog Z → ∀ i j, (small).cause i j → Z.cause i j :=
  ⟨rebuild given,fun _ data ok _ _ edge => below data ok edge⟩

theorem necessary_iff (given : GraphLift z n cold X Y) :
    (∀ Z : Execution (Event q) Nat, GraphLift z n cold X Z → Z.cause i j) ↔
      Chain rel i j :=
  ⟨fun all => all _ (rebuild given),
    fun path _ pair => below pair.original.original pair.original.run.valid path⟩

#assert_proof_axioms rebuild
#assert_proof_axioms leastGraph
#assert_proof_axioms necessary_iff
#print axioms leastGraph
#print axioms necessary_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
