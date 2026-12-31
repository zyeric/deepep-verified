import ParamClock
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

namespace Q

namespace Plan
variable {q : Q} {h : q.Valid} (t : Plan h)

def serial (t : Plan h) (d : Input) (v : Values q) : q.Ex where
  readsFrom := t.source
  readValue := fun r => write d v (t.source r)
  coherence := fun a b => access a = .write ∧ access b = .write ∧ addr a = addr b ∧ t.lt a b
  cause := t.lt

include t
theorem consistent (d : Input) (v : Values q) : Consistent (program d v) (t.serial d v) where
  rfIsWrite hr := (t.basic hr).1
  rfSameAddress hr := (t.basic hr).2.1
  valueAgreement _ := rfl
  programOrderCausal hp := t.advance hp
  directSyncCausal hr _ _ _ := (t.basic hr).2.2
  causeTrans := t.trans
  causeIrrefl := t.irrefl
  coherenceTyped hc := ⟨hc.1,hc.2.1,hc.2.2.1⟩
  coherenceTrans ab bc :=
    ⟨ab.1,bc.2.1,ab.2.2.1.trans bc.2.2.1,t.trans ab.2.2.2 bc.2.2.2⟩
  coherenceIrrefl _ hc := t.irrefl _ hc.2.2.2
  coherenceTotal wa wb ad ne := (t.separate wa wb ad ne).imp
    (fun l => ⟨wa,wb,ad,l⟩) (fun l => ⟨wb,wa,ad.symm,l⟩)
  causalWritesCoherent wa wb ad l := ⟨wa,wb,ad,l⟩
  initializationCoherent {a b} wa wb ad ha hb := by
    refine ⟨wa,wb,ad,?_⟩
    cases a with
    | prior c =>
      apply t.lower c b
      intro x he
      subst b
      exact hb trivial
    | _ => exact False.elim ha
  noCommunicationCycle l comm := by
    cases comm with
    | readsFrom hr => exact t.irrefl _ (t.trans l (t.basic hr).2.2)
    | fromRead hr hc => exact t.irrefl _ (t.trans l (t.latest hr hc.2.1 hc.2.2.1 hc.2.2.2))

theorem witness (d : Input) (hd : legal d q) (init : Cell → Nat) :
    ∃ v : Values q, v.initial = init ∧ ∃ e, Run d h v e ∧ ∀ k, e.readsFrom (.poll k) = .pay (t.grant k) := by
  let v : Values q := ⟨init,fun j w => wire d q j (.x w),answer d q⟩
  refine ⟨v,rfl,t.serial d v, ⟨t.consistent d v,h.chosen,t.room,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,fun _ => rfl⟩
  · exact fun _ _ _ l => .inl l
  · intro j u
    have := (h.select (h.endpoint j)).isLt
    change t.lt _ _
    simp only [lt,clock,Valid.endpoint] at *
    exact .inr ⟨trivial,by omega⟩
  · intro i j u l
    have := h.nondecreasing (i:=i) (j:=j) (by omega)
    change t.lt _ _
    simp only [lt,clock]
    omega
  · intro j u _
    change t.lt _ _
    simp only [lt,clock,Valid.endpoint]
    exact .inr ⟨trivial,by omega⟩
  · intro k f
    have := t.room k
    change t.lt _ _
    simp only [lt,clock]
    omega
  · intro j w
    change t.lt _ _
    simp [lt,clock]
  · intro j w
    change t.lt _ _
    simp [lt,clock]
  · intro j w
    change t.lt _ _
    simp [lt,clock]
  · exact fun i j w l => t.retireLt i j w (by omega)
  · exact fun j _ => .inl (Nat.lt_succ_of_le (h.partition j).2.1)
  · exact fun _ _ => rfl
  · exact fun j => (compute_ok d hd j).symm
end Plan
#assert_proof_axioms Plan.witness
end Q
end CommVerify.DeepEP.Normal
