import AMFieldPath

/-! Keep the actual execution at every cut. Independent cut executions
also have fixed sources and the field-specific result paths. Minimality
is for forcing the selected order in programs contained in flow. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent Execution)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Ended byCut)
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "base" => ordered (program sch) (steps u cold p)

def Results (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) :=
  ∀ k, ∀ e : Ended v, e.last < k → ∀ f,
    Result u p (maskP (ordered (program sch) R) (byCut sch k))
      (maskX X (byCut sch k)) e f

theorem projected (ok : Consistent (ordered (program sch) R) X)
    (cover : Covers (program sch) X.cause) (deps : ∀ i j, Edge p i j → X.cause i j) :
    LocalRun u cold R X ∧ Results u cold p R X := by
  have good := runOf u cold ok cover
  refine ⟨good,?_⟩
  intro k e done f
  exact cutResult u cold p (R := restricted R (byCut sch k)) (good.cuts k)
    (cover.mask (byCut sch k))
    (fun i j d live => ⟨depsInside u cold p (parent p d) live,live,deps i j d⟩) e done f

theorem run (ok : Consistent base X) :
    LocalRun u cold (steps u cold p) X ∧ Results u cold p (steps u cold p) X :=
  projected u cold p ok (fun i j loc => (coverage u cold p i j loc).causal ok)
    (fun _ _ d => ok.programOrderCausal (.inr d))

theorem finite {k : Nat} (ok : Consistent (maskP base (byCut sch k)) X) :
    FixedReads (maskP base (byCut sch k)) sch X ∧
    ∀ e : Ended v, e.last < k → ∀ f, Result u p (maskP base (byCut sch k)) X e f := by
  have cover : Covers (maskP (program sch) (byCut sch k)) X.cause := by
    apply basis_cause ((Clocked.serial sch).mask (byCut sch k))
      ((trace_ranked u.bytes cold p).mask (byCut sch k))
      (R := restricted (steps u cold p) (byCut sch k)) _ ok
    intro i j pair
    rw [← basis_cut] at pair
    exact ⟨pair.1,pair.2.1,.inl pair.2.2⟩
  refine ⟨cutReads u cold (R := restricted (steps u cold p) (byCut sch k)) ok cover,?_⟩
  intro e done f
  apply cutResult u cold p (R := restricted (steps u cold p) (byCut sch k)) ok cover _ e done f
  intro i j d top
  exact ok.programOrderCausal ⟨depsInside u cold p (parent p d) top,top,.inr d⟩

theorem canonical :
    let X := least sch (steps u cold p)
    LocalRun u cold (steps u cold p) X ∧ Results u cold p (steps u cold p) X ∧
    FamilyAt u cold (steps u cold p) X ∧
    ∀ Y, Consistent base Y → ∀ i j, X.cause i j → Y.cause i j := by
  have ok := Deps.anyLeast (_root_.W2.Stream.spans u.bytes cold p) (chronological u cold p)
  obtain ⟨good,data⟩ := run u cold p ok
  exact ⟨good,data,good.clock.mpr (least_time (chronological u cold p)),
    fun _ valid _ _ edge => Chain.causal edge valid⟩

theorem minimal (sub : ∀ i j, R i j → flow u cold p i j) :
    (∀ Y, Consistent (ordered (program sch) R) Y → Consistent base Y) ↔
    ∀ i j, steps u cold p i j → R i j := by
  constructor
  · intro all
    have ok := Deps.anyLeast (_root_.W2.Stream.spans u.bytes cold p)
      (Deps.chronological u cold p sub)
    exact (generates_iff u cold p sub).mp (fun _ _ h => (all _ ok).programOrderCausal h)
  exact fun keep _ => weaken (P := ordered (program sch) R) (R := steps u cold p) keep

theorem minimalCut (sub : ∀ i j, R i j → flow u cold p i j) (k : Nat) :
    (∀ Y, Consistent (maskP (ordered (program sch) R) (byCut sch k)) Y →
      Consistent (maskP base (byCut sch k)) Y) ↔
    ∀ i j, steps u cold p i j → byCut sch k j → R i j := by
  constructor
  · intro all i j edge top
    have past := Deps.cutClosed u cold p k
    have ok := all _ (Deps.closedLeast u cold p sub past)
    have left := past i j (inFlow u cold p i j edge) top
    have forced := ok.programOrderCausal (a := i) (b := j) ⟨left,top,edge⟩
    exact Deps.essential_direct u cold p (required u cold p edge) R sub forced.2.2
  intro keep Y ok
  exact weaken (P := maskP (ordered (program sch) R) (byCut sch k))
    (R := restricted (steps u cold p) (byCut sch k))
    (fun i j h => ⟨h.1,h.2.1,keep i j h.2.2 h.2.1⟩) ok

#assert_proof_axioms projected
#assert_proof_axioms run
#assert_proof_axioms finite
#assert_proof_axioms canonical
#assert_proof_axioms minimal
#assert_proof_axioms minimalCut
#print axioms run
#print axioms minimalCut
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
