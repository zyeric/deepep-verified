import AMGateLatest
import AMGapClosed

/-! Exact device agreement, universal results, and the weaker
observation of selected data only, all on one supplied graph.
Orders are quantified outside their consistent executions. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open _root_.W2.Stream (Posting Issue)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder FieldOrder.CutOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 33000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}
local notation "model0" => W2.Rise.model u fit h done

structure TimedGraph (z : Supplied u fit h done) : Prop extends ExactGraph z where
  reflect : ∀ p : Posting v,
    let X := exactDevice z p
    Realizes z p z.source.g.x.cause X ∧ Cell X = Visible z ∧ Returns z X ∧
      (∀ t k, Channel.Carries z p X t k) ∧
      ∀ C : (Issue v → Nat) → Prop,
        (Joint z p C X ↔ ∀ t, C t → DeviceClocks v n t) ∧
        (CompleteAgreement z p C ↔ ∀ t, C t → ByRead p t ∧ GateTest v n t) ∧
        (CompleteAgreement z p C → Channel.greatest z p C = X)
  extrema : GateTest v n Issue.start →
    ∃ last : Issue v → Nat, (∀ i, FirstCeiling v n i (last i)) ∧
      (∀ i, i.start < last i) ∧ DeviceClocks v n last ∧
      ∀ p : Posting v,
        ClockLimits p (DeviceClocks v n) (fun e => last e.issue) ∧
        ∀ C : (Issue v → Nat) → Prop,
          Joint z p C (exactDevice z p) ↔
            ∀ t, C t → ∀ i, i.start ≤ t i ∧ t i ≤ last i
  classes : ∀ p : Posting v,
    ((∃ C : (Issue v → Nat) → Prop, (∃ t, C t) ∧ CompleteAgreement z p C) ↔
      GateTest v n Issue.start) ∧
    (CompleteAgreement z p (MaxWindow u h.cold p) ↔ GateTest v n Issue.start) ∧
    (CompleteAgreement z p (MaxStrict u h.cold p) ↔ GateTest v n Issue.start) ∧
    (CompleteAgreement z p (Delay p) ↔ Subsingleton (Issue v)) ∧
    (CompleteAgreement z p (ByRead p) ↔ Subsingleton (Issue v))
  dataOnly : ∀ p : Posting v,
    DataResults u h.cold p (DataEdge u h.cold p) ∧
    (∀ R, InclusionMinimal u h.cold p R ↔ R = DataEdge u h.cold p) ∧
    ∀ R, (∀ i j, R i j → flow u h.cold p i j) →
      (DataResults u h.cold p R ↔ ∀ i j, DataEdge u h.cold p i j → R i j)

theorem timedGraph (main : Endpoint model0) : TimedGraph model0 := by
  refine ⟨exactGraph main,?_,latestAgreement main,?_,?_⟩
  · intro p X
    obtain ⟨real,tab,terminal,carry,_⟩ := chooseFirst main p
    exact ⟨real,tab,terminal,carry,fun _ => ⟨allDeviceClocks main p,gateExact main,
      greatest_eq (onGraph main)⟩⟩
  · intro p
    have start := maxStartAgreement main p
    exact ⟨(someAgreement_iff_max main p).trans start,start,
      (strictAgreement main p).trans initialPlus_iff.symm,allDelay_iff main p,allByRead_iff main p⟩
  intro p
  exact ⟨finishedData u h.cold p done,fun _ => finishedMinimal_iff u h.cold p done,
    fun _ => finishedData_iff u h.cold p done⟩

#assert_proof_axioms timedGraph
#print axioms timedGraph
end Q1.Progress.Output.Dispatch.Late.Night.AM
