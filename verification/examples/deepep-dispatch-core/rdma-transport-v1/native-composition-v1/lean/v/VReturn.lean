import VSharp

/-! The fresh decision can recover on the original native semantics.
A precisely localized, genuinely stale flag is necessary and sufficient
in the needsOld class. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {a : Input} {u : Run a} {d : D} {i n : Nat}

theorem OldFlag.stale (old : OldFlag u d i) : ¬ Now u i := by
  obtain ⟨r,l,_,_,ret,zero⟩ := old
  intro now
  rw [show u.values i = _ from now] at zero
  change ((u.state i).ports d r).retired.toNat = 0 at zero
  rw [ret] at zero
  contradiction

theorem returns (init : u.state 0 = World.initial a) (h : Viable .history u d n)
    (bad : ¬Viable .fresh u d n) :
    let w := witness .history u d n
    let k := (repair .history (u.state n) d).length
    Success .history u w d n ∧ 0 < k ∧ k ≤ 2 ∧
      OldFlag w d (n+k-1) ∧ (∀ t, n ≤ t → t ≠ n+k-1 → Now w t) ∧
      ∀ t, n ≤ t → (Viable .fresh w d t ↔ n+k ≤ t) := by
  intro w k
  obtain ⟨ok,_,late,unique⟩ := construct init h
  obtain ⟨j,done⟩ := ok.done
  obtain ⟨lt,complete,_⟩ := done j (Nat.le_refl _)
  obtain ⟨s⟩ := (ok.streams 0).1
  obtain ⟨i,lo,_,old⟩ := forced init bad ok.same (Nat.le_of_lt lt) complete (s.point j).paired.reads
  have endAt : i+1 = n+k := unique i lo old.stale
  have equal : n+k-1 = i := by omega
  rw [equal]
  have current (t) (le : n ≤ t) (ne : t ≠ i) : Now w t := by
    apply Classical.byContradiction
    intro e
    have eq : t+1 = n+k := unique t le e
    omega
  refine ⟨ok,by omega,historyBound h,old,current,?_⟩
  intro t le
  constructor
  · intro ready
    apply Nat.le_of_not_gt
    intro early
    exact bad ((sameTest init ok.same _ _).mpr
      (freshClosed rfl le (fun j l r => current j l (by omega)) ready))
  intro after
  have atStart := (aligned_iff _).mp (alignedStage init h).result
  exact ⟨(s.point t).paired.reads,.inl ((aligned_iff _).mpr (compatibleAfter atStart late after))⟩

theorem recoversInOne :
    let w := witness .history SplitVote.run 0 22
    Same SplitVote.run w 22 ∧ w.Fair ∧ ¬Viable .fresh w 0 22 ∧
      OldFlag w 0 22 ∧ Viable .fresh w 0 23 ∧ ¬Viable .history SplitVote.run 0 23 := by
  intro w
  have ok := (Split.oldCuts 22).mpr (Nat.le_refl _)
  have no : ¬Viable .fresh SplitVote.run 0 22 := by rw [Split.freshCuts]; decide
  obtain ⟨good,_,_,old,_,threshold⟩ := returns rfl ok no
  have one : (repair .history (SplitVote.run.state 22) 0).length = 1 := by
    rw [Split.cuts.2.2.2.2.2.2.2.2]
    rfl
  rw [one] at old threshold
  exact ⟨good.same,good.fair,fun h => no ((sameTest rfl good.same _ _).mpr h),old,
    (threshold 23 (by decide)).mpr (by decide),by rw [Split.oldCuts]; decide⟩

#assert_proof_axioms returns
#assert_proof_axioms recoversInOne
end Q1.Progress.Viability
