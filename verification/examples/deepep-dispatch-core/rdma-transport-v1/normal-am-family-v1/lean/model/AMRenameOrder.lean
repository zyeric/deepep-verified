import AMRenameData

/-! Moving the base clock across postings preserves the serial order
at one address. This does not compare the two global orders. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Shift.Rel
open _root_.W2.Stream (Posting Event)
open EveningC.SerialCut (program prior execution)
open Channel
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {p q : Posting v} {i i' : Event p} {j j' : Event q}
    (a : Rel p q i j) (b : Rel p q i' j') (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes cold q
include a b done

theorem samePrior (same : (old).addr i = (old).addr i') :
    prior old i i' ↔ prior new j j' := by
  have h : Delay p q.tick := postingDelay cold done p (t := q.tick) ⟨q,rfl⟩
  refine (slowClock u.bytes cold p q.tick h i i' same).symm.trans ?_
  change prior (raw u.bytes cold p q.tick) i i' ↔ prior new j j'
  have l : (raw u.bytes cold p q.tick).time i = (new).time j := a.clock u cold done q.tick
  have r : (raw u.bytes cold p q.tick).time i' = (new).time j' := b.clock u cold done q.tick
  unfold prior
  rw [l,r]

theorem conflict : AM.conflict (program old) i i' ↔ AM.conflict (program new) j j' := by
  simp only [AM.conflict,program,a.access u cold done,b.access u cold done,
    a.location u cold done,b.location u cold done]

theorem order : localOrder (program old) i i' ↔ localOrder (program new) j j' := by
  constructor
  · rintro ⟨ord,hit⟩
    exact ⟨(a.samePrior b u cold done hit.1).mp ord,(a.conflict b u cold done).mp hit⟩
  rintro ⟨ord,hit⟩
  exact ⟨(a.swap.samePrior b.swap u cold done hit.1).mp ord,(a.conflict b u cold done).mpr hit⟩

theorem basis : AM.basis (program old) i i' ↔ AM.basis (program new) j j' := by
  constructor
  · rintro ⟨edge,none⟩
    refine ⟨(a.order b u cold done).mp edge,?_⟩
    rintro ⟨k,l,r⟩
    obtain ⟨x,c⟩ := Shift.reverse cold done p k
    exact none ⟨x,(a.order c u cold done).mpr l,(c.order b u cold done).mpr r⟩
  rintro ⟨edge,none⟩
  refine ⟨(a.order b u cold done).mpr edge,?_⟩
  rintro ⟨k,l,r⟩
  obtain ⟨x,c⟩ := Shift.total cold done q k
  exact none ⟨x,(a.order c u cold done).mp l,(c.order b u cold done).mp r⟩

theorem coherence : (execution old).coherence i i' ↔ (execution new).coherence j j' := by
  constructor
  · rintro ⟨x,y,same,ord⟩
    exact ⟨(a.access u cold done).symm.trans x,(b.access u cold done).symm.trans y,
      (a.location u cold done).symm.trans (same.trans (b.location u cold done)),
      (a.samePrior b u cold done same).mp ord⟩
  rintro ⟨x,y,same,ord⟩
  exact ⟨(a.access u cold done).trans x,(b.access u cold done).trans y,
    (a.location u cold done).trans (same.trans (b.location u cold done).symm),
    (a.swap.samePrior b.swap u cold done same).mp ord⟩

#assert_proof_axioms samePrior
#assert_proof_axioms conflict
#assert_proof_axioms order
#assert_proof_axioms basis
#assert_proof_axioms coherence
#print axioms samePrior
#print axioms basis
end Q1.Progress.Output.Dispatch.Late.Night.AM.Shift.Rel
