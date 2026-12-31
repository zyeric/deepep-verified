import AMFieldStitch

/-! Use the same target graph z for the observed prefix, the logical
continuation and the eventual host observations. The target program
has field steps. The clock criterion is about actual prefix causes. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting byCut)
open Q1.Progress.Evening (Provider)
open Entrance
open Cross (SamePrefix Keeps InOrder stitch)
set_option maxRecDepth 65536
set_option maxHeartbeats 19500000

variable {B : Launch} {v w : Pair.Trace B} {n m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {cold : v.state 0 = Pair.initial B} {p : Posting v} {q : Posting w}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {same : Viability.PairedSame v w n}
local notation "maskX" => _root_.W2.Mask.execution
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

structure Lift (z : Supplied u fit h done) (n : Nat) (cold : v.state 0 = Pair.initial B)
    (X : Execution (Event p) Nat) (Y : Execution (Event q) Nat) : Prop where
  original : SamePrefix u cold h.cold n X Y
  run : LocalRun u h.cold (steps u h.cold q) Y
  results : Results u h.cold q (steps u h.cold q) Y
  full : Cell Y = Visible z
  host : Returns z Y
  stages : ∀ k, Mirrors z k Y
  calendar : FamilyAt u h.cold (steps u h.cold q) Y ↔ InOrder u cold n X
  cells : ∀ k, k ≤ n → Cell X k = Cell Y k ∧ Cell X k = Visible z k

theorem lifted (main : Endpoint z) (kept : Keeps same p q) (s : Fragment u cold n X) :
    Lift z n cold X (stitch u cold h.cold n q X) := by
  let c := _root_.W2.Stream.trace u.bytes h.cold q
  let T := steps u h.cold q
  let Y := stitch u cold h.cold n q X
  have ok := stitched s kept h.cold
  obtain ⟨good,data⟩ := run u h.cold q ok
  have pair := observed s kept h.cold
  have eq := viaCells z main.data good.toTables
  have cover : Covers (program c) Y.cause :=
    fun i j loc => (coverage u h.cold q i j loc).causal ok
  refine ⟨pair,good,data,eq,returns z main eq,?_,
    good.clock.trans (Cross.stitchClock u cold h.cold kept X),?_⟩
  · intro k
    exact mirror z (k := k) (R := restricted T (byCut c k)) (X := maskX Y (byCut c k))
      main.data (good.cuts k) (cover.mask (byCut c k))
  intro k le
  have a := pair.cells same le
  exact ⟨a,a.trans (congrFun eq k)⟩

theorem liftedRun (main : Endpoint z) (kept : Keeps same p q) (g : Builds u cold p R)
    (ok : Consistent (ordered (program sch) R) X) :
    let Y := stitch u cold h.cold n q (maskX X (byCut sch n))
    Lift z n cold X Y ∧ (FamilyAt u cold R X → FamilyAt u h.cold (steps u h.cold q) Y) := by
  have part := lifted main kept (whole g ok n)
  have cal := part.calendar.trans (Cross.orderMask u cold n X)
  refine ⟨⟨Cross.unmask part.original,part.run,part.results,part.full,part.host,
    part.stages,cal,part.cells⟩,?_⟩
  intro time
  have clock := (fromBuilds u cold p g ok).1.clock.mp time
  exact cal.mpr (fun i j a b edge => clock i j a.1 b.1 edge)

/-- For a stronger input program the two statements hold of exactly
one and the same constructed logical execution. -/
theorem joint (main : Endpoint z) (kept : Keeps same p q) (gen : Generates u cold p R)
    (ok : Consistent (ordered (program sch) R) X) :
    let Y := stitch u cold h.cold n q (maskX X (byCut sch n))
    Cross.Lift z n cold X Y ∧ Lift z n cold X Y :=
  ⟨(Cross.liftedRun main kept gen ok).1,
    (liftedRun main kept (fun i j edge => gen i j (inLinks u cold p i j edge)) ok).1⟩

#assert_proof_axioms lifted
#assert_proof_axioms liftedRun
#assert_proof_axioms joint
#print axioms liftedRun
#print axioms joint
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
