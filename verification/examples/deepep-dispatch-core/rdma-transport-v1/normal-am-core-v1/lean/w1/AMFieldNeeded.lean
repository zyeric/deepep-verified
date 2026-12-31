import AMFieldBuild
import AMEndedDemand

/-! On receipts of a finished trajectory the selected paths witness
every selected dependency. The necessity statement is relative to
the local basis and to presentations inside the old flow relation. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Issue)
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem forcesEdges (served : ∀ i : Issue v, Deps.Served i)
    (results : Results u cold p R X) :
    ∀ i j, Edge p i j → X.cause i j := by
  intro i j edge
  cases edge with
  | input q g =>
    obtain ⟨e,rfl⟩ := served q
    obtain ⟨t,hit,eq⟩ := (support g g).mp (.inl rfl)
    rw [← eq]
    have r := results (e.last+1) e (Nat.lt_succ_self _) g
    exact (r.route t hit).copied.2.2
  | post x g =>
    obtain ⟨e,hit⟩ := served x.val
    have id : p.done e = x := Subtype.ext hit
    obtain ⟨t,operand,eq⟩ := (support g g).mp (.inl rfl)
    rw [← id,← eq]
    have r := results (e.last+1) e (Nat.lt_succ_self _) g
    exact (r.route t operand).posted.2.2
  | save e w =>
    have r := results (e.last+1) e (Nat.lt_succ_self _) (.x w)
    exact ((r.route (.x w) (.inr ⟨w,rfl,rfl⟩)).staged w rfl).2.2
  | arg e w =>
    have r := results (e.last+1) e (Nat.lt_succ_self _) (.x w)
    exact (r.used w rfl).2.2
  | scalar e t f hit =>
    have r := results (e.last+1) e (Nat.lt_succ_self _) f
    exact (r.route t (.inl hit)).selected.2.2

theorem selected_iff (served : ∀ i : Issue v, Deps.Served i)
    (ok : Consistent (ordered (program sch) R) X) (cov : Covers (program sch) X.cause) :
    Results u cold p R X ↔ ∀ i j, Edge p i j → X.cause i j :=
  ⟨forcesEdges u cold p served,fun d => (projected u cold p ok cov d).2⟩

theorem needed (served : ∀ i : Issue v, Deps.Served i)
    (sub : ∀ i j, R i j → flow u cold p i j)
    (keys : ∀ i j, basis (program sch) i j → R i j) :
    (∀ Y, Consistent (ordered (program sch) R) Y → Results u cold p R Y) ↔
    ∀ i j, steps u cold p i j → R i j := by
  constructor
  · intro all
    have ok := Deps.anyLeast (_root_.W2.Stream.spans u.bytes cold p)
      (Deps.chronological u cold p sub)
    have edges := forcesEdges u cold p served (all _ ok)
    apply (generates_iff u cold p sub).mp
    rintro i j (key|dep)
    · exact .edge (keys i j key)
    exact edges i j dep
  exact fun keep _ ok => (fromBuilds u cold p (builds u cold p keep) ok).2

theorem finished_iff {m : Nat} (done : v.Finished m)
    (sub : ∀ i j, R i j → flow u cold p i j)
    (keys : ∀ i j, basis (program sch) i j → R i j) :
    (∀ Y, Consistent (ordered (program sch) R) Y → Results u cold p R Y) ↔
    ∀ i j, steps u cold p i j → R i j := by
  apply needed u cold p _ sub keys
  intro i
  obtain ⟨e,hit,_⟩ := Deps.servedAt cold done i
  exact ⟨e,hit⟩

#assert_proof_axioms forcesEdges
#assert_proof_axioms selected_iff
#assert_proof_axioms needed
#assert_proof_axioms finished_iff
#print axioms finished_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
