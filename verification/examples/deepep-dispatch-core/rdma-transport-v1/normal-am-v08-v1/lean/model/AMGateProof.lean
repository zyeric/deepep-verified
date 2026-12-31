import AMGateSteps
import AMGateBasis

/-! Sufficient clock test. Physical cut closure compares the two
actual entrance times. Inner-cell microorder rules out just the ties
where moving a peer write or moving a landing back to its pack
could otherwise break monotonicity. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open _root_.W2.Stream (Posting Issue Event)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 33000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d d' : D}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {p : Posting v}
    {t : Issue v → Nat} {C : (Issue v → Nat) → Prop}
local notation "model0" => W2.Rise.model u fit h done

theorem Visit.copyUpper (a : Visit v d n) (legal : ByRead p t) :
    t a.issue ≤ a.clock.finish := legal.upper a.endAt

theorem phaseOrder (a : Visit v d n) (b : Visit v d' n)
    {e f : ((model0).source).g.E} {x r y s : Nat}
    (legal : ByRead p t) (test : GateOrder v n t)
    (left : Phase (model0).source a t e x r) (right : Phase (model0).source b t f y s)
    (edge : ((model0).source).g.x.cause e f) (seen : r ≤ s) : x ≤ y := by
  have l := a.line.ordered
  have r0 := b.line.ordered
  have fin := test.finish a b
  have lower := b.copyLower legal
  have upper := a.copyUpper legal
  cases left with
  | landing fg ea =>
    cases right with
    | landing gg eb =>
      rw [ea,eb] at edge
      exact test.landLand a b ((landingCause_iff u fit h done a b fg gg).mp edge)
    | copy _ _ | posting _ _ | result _ _ => omega
  | copy before after =>
    cases right with
    | landing gg eb =>
      rw [eb] at edge
      exact test.copyLand a b (afterBeforeLand u fit h done a b after gg edge)
    | copy _ _ | posting _ _ | result _ _ => omega
  | posting use ea =>
    rw [ea] at edge
    cases right with
    | landing gg eb =>
      rw [eb] at edge
      exact test.putLand a b (slotBeforeLand u fit h done a b use gg edge)
    | copy before _ => exact test.putCopy a b (slotBeforeCopy u fit h done a b use before edge)
    | posting use' eb =>
      rw [eb] at edge
      have less := (slotCause_iff u fit h done a b use use').mp edge
      rw [a.started,b.started] at less
      exact test.putPut a b less
    | result _ _ => omega
  | result _ _ =>
    cases right <;> omega

theorem gateBound (main : Endpoint model0) (legal : ByRead p t) (test : GateOrder v n t)
    {i j : Event p} {e f : ((model0).source).g.E} (a : Image p (model0).source i e) (b : Image p (model0).source j f)
    (edge : ((model0).source).g.x.cause e f) :
    stamp (raw u.bytes h.cold p t) i ≤ stamp (raw u.bytes h.cold p t) j := by
  obtain ⟨_,x,r,ra,l⟩ := matchedPhase t (onGraph main) a
  obtain ⟨_,y,s,sb,right⟩ := matchedPhase t (onGraph main) b
  have seen : r ≤ s :=
    Nat.le_of_lt_succ ((ra (s+1)).mp
      (main.data.timing.family.past _ _ _ edge ((sb (s+1)).mpr (Nat.lt_succ_self _))))
  exact phaseOrder x y legal test l right edge seen

theorem allGates (main : Endpoint model0) (law : ∀ t, C t → ByRead p t ∧ GateTest v n t) :
    CompleteAgreement model0 p C := by
  apply (fullDevice_iff (onGraph main)).mpr
  refine ⟨fun t mt => (law t mt).1,?_⟩
  intro i j e f a b edge t mt
  obtain ⟨legal,test⟩ := law t mt
  exact gateBound main legal ((gateTest_iff legal).mpr test) a b edge

theorem singletonClock (single : Subsingleton (Issue v)) :
    GateTest v n t := by
  constructor
  · intro d d' a b
    rw [visitsOfOne single a b]
  · intro d d' a b
    rw [visitsOfOne single a b]
    exact fun _ => Nat.le_refl _
  · intro d d' a b
    have ord := b.line.ordered
    rw [visitsOfOne single a b]
    omega
  intro d d' a b
  rw [visitsOfOne single a b]
  exact fun lt => (Nat.lt_irrefl _ lt).elim

theorem allByRead_iff (main : Endpoint model0) (p : Posting v) :
    CompleteAgreement model0 p (ByRead p) ↔ Subsingleton (Issue v) :=
  ⟨oneRequired main,fun one => allGates main (fun _ legal => ⟨legal,singletonClock one⟩)⟩

#assert_proof_axioms phaseOrder
#assert_proof_axioms gateBound
#assert_proof_axioms allGates
#assert_proof_axioms allByRead_iff
#print axioms allByRead_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
