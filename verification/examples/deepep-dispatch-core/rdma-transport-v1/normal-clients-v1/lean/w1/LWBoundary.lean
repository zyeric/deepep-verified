import LWPrefixData

/-! An exact stopping rule expressed in terms of preserving the logical
records. At the first rejected choice the logical record still exists,
but no single admissible completed continuation can carry the new tape. -/
namespace Q1.Progress.Output.Dispatch.Late.PrefixData
open CommVerify.DeepEP.Normal
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 49152
set_option maxHeartbeats 5000000
variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (fit : ∀ d, Output.Evening.Fits B d) (cold : v.state 0 = Pair.initial B)

theorem lossAt (i : Nat) :
    Preserving u cold fit i ∧ ¬ Preserving u cold fit (i+1) ↔ Provider v i ∧ Fault v i := by
  rw [preserving_iff,preserving_iff]
  constructor
  · rintro ⟨prior,lost⟩
    refine ⟨prior,?_⟩
    apply Classical.byContradiction
    intro good
    apply lost
    apply (prefixLegal_iff cold _).mp
    intro k lt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|before
    · subst k
      exact good
    exact (prefixLegal_iff cold i).mpr prior k before
  rintro ⟨prior,fault⟩
  exact ⟨prior,fun after => (prefixLegal_iff cold _).mpr after i (Nat.lt_succ_self _) fault⟩

theorem loss (fuel i : Nat) :
    (Online.packed v fuel).2 = .rejected i ↔
      i < fuel ∧ Preserving u cold fit i ∧ ¬ Preserving u cold fit (i+1) := by
  rw [lossAt]
  have dec := Online.checked u fit cold fuel
  have s := dec.observed
  constructor
  · intro alarm
    obtain ⟨cut,fault,legal,_⟩ := (dec.failure i).mp alarm
    have upper := s.bound.2
    exact ⟨by omega,legal,fault⟩
  rintro ⟨early,prior,bad⟩
  have before : i < (Online.packed v fuel).1 := by
    apply Nat.lt_of_not_ge
    intro le
    have valid : Provider v (Online.packed v fuel).1 := (prefixLegal_iff cold _).mp
      (fun j lt => (prefixLegal_iff cold i).mpr prior j (Nat.lt_of_lt_of_le lt le))
    have unfinished : ¬ v.Finished (Online.packed v fuel).1 := by
      intro done
      have legal := ((terminal_iff cold).mpr ⟨_,done,valid⟩).2
      exact legal i bad
    have wait := s.atStop.symm.trans ((Timeout.pending cold _).mpr ⟨valid,unfinished⟩)
    have endAt := s.limit wait
    omega
  exact s.atStop.symm.trans ((Timeout.reject cold _ i).mpr ⟨before,prior,bad⟩)

theorem unresolved (fuel : Nat) :
    (Online.packed v fuel).2 = .pending ↔
      Preserving u cold fit fuel ∧ ¬ v.Finished fuel := by
  rw [preserving_iff]
  have dec := Online.checked u fit cold fuel
  have obs := dec.observed
  constructor
  · intro pending
    have h := (dec.pending.mp pending).2
    exact (Timeout.pending cold fuel).mp (((monitor u fit cold).pending fuel).mpr h)
  rintro ⟨prior,unfinished⟩
  have le : (Online.packed v fuel).1 ≤ fuel := by simpa using obs.bound.2
  have before : Provider v (Online.packed v fuel).1 := (prefixLegal_iff cold _).mp
    (fun j lt => (prefixLegal_iff cold fuel).mpr prior j (Nat.lt_of_lt_of_le lt le))
  have early : ¬ v.Finished (Online.packed v fuel).1 := by
    intro seen
    obtain ⟨m,first⟩ := earliest seen
    exact unfinished ((first.iff cold fuel).mp (Nat.le_trans (first.2 _ seen) le))
  exact obs.atStop.symm.trans ((Timeout.pending cold _).mpr ⟨before,early⟩)

def Lost (cold : v.state 0 = Pair.initial B) :=
  ∃ i, Fault v i ∧ Preserving u cold fit i ∧ ¬ Preserving u cold fit (i+1) ∧
    (∀ k, i < k → ¬ Preserving u cold fit k) ∧
    ∀ fuel, i < fuel → Online.packed v fuel = (i+1,.rejected i)

theorem lost_iff (cold : v.state 0 = Pair.initial B) :
    Lost u fit cold ↔ ¬ ReadsLegal v := by
  constructor
  · rintro ⟨i,bad,_⟩ good
    exact good i bad
  intro no
  obtain ⟨i,bad,prior,_⟩ := (failure_iff cold).mp no
  have pair := (lossAt u fit cold i).mpr ⟨prior,bad⟩
  refine ⟨i,bad,pair.1,pair.2,?_,?_⟩
  · intro k lt ok
    exact (prefixLegal_iff cold k).mpr ((preserving_iff u cold fit k).mp ok) i lt bad
  intro fuel lt
  have alarm := (loss u fit cold fuel i).mpr ⟨lt,pair⟩
  exact Prod.ext ((((Online.checked u fit cold fuel).failure i).mp alarm).1) alarm

#assert_proof_axioms lost_iff
#assert_proof_axioms lossAt
#assert_proof_axioms loss
#assert_proof_axioms unresolved
#print axioms loss
end Q1.Progress.Output.Dispatch.Late.PrefixData
