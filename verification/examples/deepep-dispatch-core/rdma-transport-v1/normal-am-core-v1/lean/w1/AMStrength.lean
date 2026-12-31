import AMForced
import AMExtra

/-! Precise criteria for the strengthened interface with a *given*
target. R can have inversions and redundant edges. Nonemptiness is
part of each universal criterion, never obtained by implication. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Posting Issue Ended byCut)
open EveningC.SerialCut (program)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} {z : Supplied u fit h done}
    (p : Posting v) (C : (Issue v → Nat) → Prop)
    {R : Event p → Event p → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "prog" => ordered (program sch) R

def Delivers (z : Supplied u fit h done) (p : Posting v)
    (C : (Issue v → Nat) → Prop) (R : Event p → Event p → Prop) :=
  let P := ordered (program (_root_.W2.Stream.trace u.bytes h.cold p)) R
  (∃ X, Consistent P X) ∧ ∀ Y, Consistent P Y → Running z p R Y ∧
    ∀ tick, C tick → (∀ k, MatchedCut z p tick R Y k) ∧ CalendarAt u h.cold tick R Y

theorem delivers_iff (fixed0 : OnGraph z) :
    Delivers z p C R ↔ WorksF u h.cold p C R := by
  constructor
  · rintro ⟨yes,all⟩
    have force := (finishedExact u h.cold p done (R := R)).mp
      ⟨yes,fun Y ok => (all Y ok).1.exactRun⟩
    exact ⟨force.2,yes,fun Y ok t hit => ((all Y ok).2 t hit).2⟩
  rintro ⟨g,yes,each⟩
  refine ⟨yes,?_⟩
  intro Y ok
  have stable := running fixed0 g ok
  refine ⟨stable,?_⟩
  intro tick hit
  exact (stable.calendar tick).mpr
    ((FieldOrder.calendarCovered u h.cold p tick (FieldOrder.covers u h.cold p g) ok).mp
      (each Y ok tick hit))

theorem exactOrder (fixed0 : OnGraph z) :
    Delivers z p C R ↔ Acyclic R ∧
      ∀ i j, envelopeF u h.cold p C i j → Chain R i j :=
  (delivers_iff p C fixed0).trans (envelopeF_iff u h.cold p C)

theorem possible (fixed0 : OnGraph z) :
    (∃ T, Delivers z p C T) ↔ (∀ t, C t → ByRead p t) ∧ Compatible u h.cold p C :=
  (exists_congr (fun _ => delivers_iff p C fixed0)).trans (commonF_iff u h.cold p C)

theorem directLeast (fixed0 : OnGraph z) :
    let S := steps u h.cold p
    let X := least sch S
    Running z p S X ∧ (∀ t, ((∀ k, MatchedCut z p t S X k) ∧
      CalendarAt u h.cold t S X) ↔ ByRead p t) ∧
    (∀ t k, Channel.Carries z p X t k) ∧
    ∀ T Y, Builds u h.cold p T → Consistent (ordered (program sch) T) Y →
      ∀ i j, X.cause i j → Y.cause i j := by
  intro S X
  have exact0 := FieldOrder.canonical u h.cold p
  have run := running fixed0 (FieldOrder.self u h.cold p) exact0.1.valid
  refine ⟨run,?_,?_,?_⟩
  · intro t
    rw [run.allCuts t,← rawAll_iff u h.cold p t (FieldOrder.self u h.cold p) exact0.1.valid]
    exact FieldOrder.least_iff u h.cold p t
  · intro t k i j e f a b ei fj edge
    exact ⟨ei,fj,Channel.chainDevice done (fixed0.images p) fixed0.apart a b edge.2.2⟩
  intro T Y g ok i j edge
  change Chain S i j at edge
  induction edge with
  | edge e => exact (g _ _ e).causal ok
  | join _ _ l r => exact ok.causeTrans l r

theorem cutByItself (fixed0 : OnGraph z) (tick : Issue v → Nat)
    (byRead : ByRead p tick) (g : CutBuilds u h.cold p tick R k)
    (Y : Execution (Event p) Nat)
    (ok : Consistent (maskP prog (byCut (raw u.bytes h.cold p tick) k)) Y) :
    let P := maskP prog (byCut (raw u.bytes h.cold p tick) k)
    Cell Y k = Visible z k ∧
    (∀ i, P.access i = .read → Channel.CoveredRead z k Y i) ∧
    ∀ q : Ended v, q.last < k → ∀ f, FieldOrder.Result u p P Y q f := by
  intro P
  obtain ⟨read,table,out⟩ := rawFinite u h.cold p tick byRead g ok
  refine ⟨?_,fun _ rd => Channel.sourceAt fixed0.base.endpoint fixed0.host (fixed0.images p) read rd,out⟩
  funext d r s t j a b
  exact propext ((table.1 d r s t j a b).trans
    ((fixed0.base.endpoint.data.computed k).1 d r s t j a b).symm)

#assert_proof_axioms delivers_iff
#assert_proof_axioms exactOrder
#assert_proof_axioms possible
#assert_proof_axioms directLeast
#assert_proof_axioms cutByItself
#print axioms exactOrder
#print axioms directLeast
end Q1.Progress.Output.Dispatch.Late.Night.AM
