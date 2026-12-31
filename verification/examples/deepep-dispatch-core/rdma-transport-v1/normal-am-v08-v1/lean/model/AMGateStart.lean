import AMGateExact

/-! One global offer selects one channel and one site. A packet
reservation cannot tie a copy, even across destinations. Thus the
initial gate test already decides whether any nonempty family of
clocks admits complete agreement, as well as agreement on MaxWindow. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open _root_.W2.Stream (Posting Issue)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d d' : D}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {p : Posting v} {t : Issue v → Nat}
local notation "model0" => W2.Rise.model u fit h done

theorem Visit.copyNotPack (a : Visit v d n) (b : Visit v d' n) :
    a.clock.copy ≠ b.clock.pack := by
  intro eq
  have selected := (Native.Joint.eventChosen a.line.path.copy.event).select
  rw [eq] at selected
  have same := selected.symm.trans b.line.installation.chosenAt.1.select
  have moving := (((v.channel a.row.item.point.channel).logged d a.row.r a.clock.copy).mp
    (by rw [a.line.path.copy.event]; rfl)).1
  have start := (CreditBridge.packSite _ b.row.item.source b.line.installation.pack).1
  rw [same,eq,start] at moving
  unfold ownerSite at moving
  split at moving <;> contradiction

theorem initialOfAny (legal : ByRead p t) (test : GateTest v n t) :
    GateTest v n Issue.start := by
  refine ⟨test.finish,test.landLand,?_,?_⟩
  · intro d d' a b lt
    rw [a.started]
    exact Nat.le_trans (a.copyLower legal) (test.putLand a b lt)
  intro d d' a b lt
  rw [a.started]
  exact Nat.le_of_lt lt

theorem plusOfInitial (law : GateTest v n Issue.start) : GateTest v n startPlusOne := by
  refine ⟨law.finish,law.landLand,?_,?_⟩
  · intro d d' a b lt
    have earlier := law.putLand a b lt
    rw [a.started] at earlier
    change a.issue.start + 1 ≤ b.clock.pack
    rw [a.started]
    exact Nat.lt_of_le_of_ne earlier (a.copyNotPack b)
  intro d d' a b lt
  change a.issue.start + 1 ≤ b.clock.copy
  rw [a.started]
  exact lt

theorem initialPlus_iff : GateTest v n Issue.start ↔ GateTest v n startPlusOne :=
  ⟨plusOfInitial,initialOfPlus⟩

theorem maxStartAgreement (main : Endpoint model0) (p : Posting v) :
    CompleteAgreement model0 p (MaxWindow u h.cold p) ↔ GateTest v n Issue.start :=
  (maxAgreement main p).trans initialPlus_iff.symm

theorem someAgreement_iff_max (main : Endpoint model0) (p : Posting v) :
    (∃ C : (Issue v → Nat) → Prop, (∃ t, C t) ∧ CompleteAgreement model0 p C) ↔
      CompleteAgreement model0 p (MaxWindow u h.cold p) := by
  constructor
  · rintro ⟨C,⟨t,mt⟩,ok⟩
    obtain ⟨legal,test⟩ := (gateExact main).mp ok t mt
    exact (maxStartAgreement main p).mpr (initialOfAny legal test)
  intro ok
  exact ⟨_,⟨_,(startStrict u h.cold p).1⟩,ok⟩

#assert_proof_axioms Visit.copyNotPack
#assert_proof_axioms initialOfAny
#assert_proof_axioms plusOfInitial
#assert_proof_axioms initialPlus_iff
#assert_proof_axioms maxStartAgreement
#assert_proof_axioms someAgreement_iff_max
#print axioms Visit.copyNotPack
#print axioms someAgreement_iff_max
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
