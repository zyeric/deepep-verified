import ODHeadExact

/-! A persistent watched request is impossible on a served stream.
A turn eventually reaches a different channel. The necessity of this
suffix condition therefore needs no attribution of actual offers. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Head
open Q1.Progress
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

variable {B : Launch} {v : Pair.Trace B} {g h : Dispatch}
    {c : D} {k : Site} {n : Nat}

theorem leaves (served : Service v) (i : Nat) (a : D) (s : Site) :
    ∃ j, i ≤ j ∧ ¬ Request v j a s := by
  apply Classical.byContradiction
  intro never
  have on (j) (ge : i ≤ j) : Request v j a s :=
    Classical.byContradiction (fun miss => never ⟨j,ge,miss⟩)
  have other : ∃ b : D, b ≠ a := by
    by_cases z : a = 0
    · exact ⟨1,by rw [z]; decide⟩
    exact ⟨0,Ne.symm z⟩
  obtain ⟨b,ne⟩ := other
  have member : (b,Site.scan 0) ∈ Pair.order B := List.mem_flatMap.mpr
    ⟨b,List.mem_finRange _,List.mem_map.mpr ⟨Site.scan 0,by simp [roster],rfl⟩⟩
  obtain ⟨t,lo,eq⟩ := repeats (0,.idle) member (Watch.counter v i)
  have turn := Watch.ofTicks (Watch.exactTicks.mp served)
  obtain ⟨j,ge,same,_⟩ := turn.cross (n := i) (fun r l => ⟨a,s,(on r l).2⟩) lo
  rw [← same] at eq
  exact ne (Prod.mk.inj (eq.symm.trans (on j ge).1)).1

theorem discharged (served : Service v) (g : Dispatch) : PersistentAsk v g := by
  intro n c k req
  obtain ⟨j,lo,miss⟩ := leaves served n c k
  exact (miss (req j lo)).elim

theorem suffixIff (action : Issue v g) : PersistentAsk v g ↔ Service v :=
  ⟨fun pay => (turns action pay).hit,fun seen => discharged seen g⟩

theorem suffixTurns (action : Issue v g) :
    PersistentAsk v g ↔ Turns v (Watch.counter v) :=
  ⟨turns action,fun turn => discharged turn.hit g⟩

theorem forced (action : Issue v g) (lost : ¬ Service v) :
    ∃ n c k, (∀ i, n ≤ i → Request v i c k) ∧
      ∀ i, n ≤ i → g i ≠ some (Grant.owner c k) := by
  apply Classical.byContradiction
  intro none
  apply lost
  apply (suffixIff action).mp
  intro n c k stay
  apply Classical.byContradiction
  intro no
  exact none ⟨n,c,k,stay,fun i lo tag => no ⟨i,lo,tag⟩⟩

theorem fromRegrant (due : Demand.Regrant v g) : PersistentAsk v g := by
  intro n c k on
  apply due
  intro i ge
  have req := on i ge
  refine ⟨Grant.cellOf k,(identify req).1,?_⟩
  change (v.state i c).waiting (B.slice c) (resolve (B.slice c) (v.state i c) (Grant.cellOf k))
  rw [(identify req).2]
  exact req.2

theorem sameStream (action : Issue v g) (pay : PersistentAsk v g) (h : Dispatch) :
    PersistentAsk v h := discharged ((suffixIff action).mp pay) h

#assert_proof_axioms leaves
#assert_proof_axioms discharged
#assert_proof_axioms suffixIff
#assert_proof_axioms suffixTurns
#assert_proof_axioms forced
#assert_proof_axioms fromRegrant
#assert_proof_axioms sameStream
end Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Head
