import AMJoinProgram

/-! Consistency of the combined program, using every original
physical event and the chosen sources for the additional reads. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent Program)
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

variable {L D A B : Type} {P : Program L A Nat} {Q : Program D B Nat}
    {X : Execution L Nat} {Y : Execution D Nat} {R : L → D → Prop} {N : L → Prop}
    {F : Subtype N → D}
variable (l : Consistent P X) (r : Consistent Q Y) (good : ReadJoin P Q X Y R N F)
local notation "G" => program P Q R N F
local notation "Z" => execution X Y R N F

include l r good in
theorem joined : Consistent G Z := by
  constructor
  · rintro (a|i) rd
    · exact r.rfIsWrite rd
    exact good.writer i
  · rintro (a|i) rd
    · exact r.rfSameAddress rd
    rfl
  · rintro (a|i) rd
    · exact r.valueAgreement rd
    exact good.value i
  · rintro a b (ord|⟨i,j,first,second,ord⟩)
    · cases a <;> cases b
      · exact r.programOrderCausal ord
      all_goals cases ord
    exact (logical l good.toOrder first second).mpr (l.programOrderCausal ord)
  · rintro (a|i) rd rel acq scope
    · exact r.directSyncCausal rd rel acq scope
    cases acq
  · exact fun a b => trans l r good.toOrder a b
  · exact irrefl l r
  · rintro (a|i) (b|j) co
    · exact r.coherenceTyped co
    all_goals cases co
  · rintro (a|i) (b|j) (c|k) one two
    · exact r.coherenceTrans one two
    all_goals first | cases one | cases two
  · rintro (a|i)
    · exact r.coherenceIrrefl a
    exact fun h => h
  · rintro (a|i) (b|j) wa wb addr ne
    · exact r.coherenceTotal wa wb addr (fun eq => ne (congrArg Sum.inl eq))
    all_goals first | cases wa | cases wb
  · rintro (a|i) (b|j) wa wb addr pre
    · exact r.causalWritesCoherent wa wb addr pre
    all_goals first | cases wa | cases wb
  · rintro (a|i) (b|j) wa wb addr init regular
    · exact r.initializationCoherent wa wb addr init regular
    all_goals first | cases wa | cases wb
  · exact fun edge => noCycle l r good edge

#assert_proof_axioms joined
#print axioms joined
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
