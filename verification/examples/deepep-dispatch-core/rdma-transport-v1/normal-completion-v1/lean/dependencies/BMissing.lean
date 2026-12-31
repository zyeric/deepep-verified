import BProbeEquality

/-! If exact endpoint backing fails anywhere in a finite tape, locate
its first failed request. Both the sample and the missing amount survive
arbitrary continuation of this tape. No fairness or F2 oracle is used. -/
namespace Q1.Progress.Native.Joint.Endpoint
open Extra.Fifo (applied)
variable {B : Launch} {v w : Pair.Trace B} {n i : Nat} {c d : D} {s : S} {t m : Nat}

structure Missing (v : Pair.Trace B) (i : Nat) (c d : D) (s : S) (t m : Nat) : Prop where
  first : Accepts v i
  asked : Samples (B.slice c) ((v.channel c).state i) ((v.channel c).offer i) d s t
  amount : creditRead (B.slice c) ((v.channel c).state i) ((v.channel c).offer i) s d = m
  absent : ∀ j, j ≤ i → applied (v.channel c) d s j ≠ m

theorem firstMissing (bad : ¬ Accepts v n) :
    ∃ i c d s t m, i < n ∧ Missing v i c d s t m := by
  induction n with
  | zero =>
    exact (bad (fun _ _ lt => (Nat.not_lt_zero _ lt).elim)).elim
  | succ k ih =>
    by_cases before : Accepts v k
    · apply Classical.byContradiction
      intro none
      apply bad
      intro c j lt d s t read
      by_cases early : j < k
      · exact before c j early d s t read
      have equal : j = k := by omega
      subst j
      apply Classical.byContradiction
      intro no
      exact none ⟨k,c,d,s,t,_,Nat.lt_succ_self _,before,read,rfl,
        fun p le yes => no ⟨p,le,yes⟩⟩
    · obtain ⟨j,c,d,s,t,m,lt,h⟩ := ih before
      exact ⟨j,c,d,s,t,m,by omega,h⟩

theorem Missing.keep (e : Missing v i c d s t m)
    (eq : ∀ b, CommonPast (v.channel b) (w.channel b) (i+1)) :
    Missing w i c d s t m := by
  have a := (eq c).states i (Nat.le_succ _)
  have b := (eq c).offers i (Nat.lt_succ_self _)
  refine ⟨fun b => ((eq b).earlier (Nat.le_succ _)).backing (e.first b),?_,?_,?_⟩
  · rw [← a,← b]
    exact e.asked
  · rw [← a,← b]
    exact e.amount
  · intro j le
    rw [applied,← (eq c).states _ (Nat.le_succ_of_le le)]
    exact e.absent _ le

theorem Missing.position (e : Missing v i c d s t m) :
    (v.offer i).channel = c ∧ (∀ other, other ≠ c → v.state (i+1) other = v.state i other) ∧
    4 ≤ (B.slice c).ticket d s t ∧ 5 ≤ (B.slice c).total d s ∧
    ((v.state (i+1) c).tx s).cache d (Input.warp t) = m := by
  have selected : (v.offer i).channel = c := by
    apply Classical.byContradiction
    intro other
    have site : ((v.offer i).atChannel c).site = .start s t := e.asked.site
    simp [Choice.atChannel,other,fresh] at site
  have need := firstPossible e.asked
  have edge := frame ((v.channel c).reached i) ((v.channel c).step i)
  exact ⟨selected,fun _ diff => Pair.isolated (v.step i) _ (fun same => diff (same.symm.trans selected)),
    need.1,need.2,(e.asked.cache edge).trans e.amount⟩

theorem Missing.gap (e : Missing v i c d s t m) (cold : v.state 0 = Pair.initial B) :
    0 < m ∧ m < applied (v.channel c) d s i ∧ ∀ j, applied (v.channel c) d s j ≠ m := by
  have initial : applied (v.channel c) d s 0 = 0 := by
    rw [applied,coldChannel v cold c]; rfl
  have pos := e.absent 0 (Nat.zero_le _)
  have lt : m < applied (v.channel c) d s i := by
    apply Nat.lt_of_le_of_ne _ (Ne.symm (e.absent _ (Nat.le_refl _)))
    rw [← e.amount,e.asked.value]
    exact Nat.min_le_right _ _
  refine ⟨by omega,lt,?_⟩
  intro j
  by_cases le : j ≤ i
  · exact e.absent _ le
  have mono : applied (v.channel c) d s i ≤ applied (v.channel c) d s j :=
    (((v.channel c).grows (Nat.le_of_not_ge le)).link d s).applied
  omega

theorem Missing.threshold (e : Missing v i c d s t m) (cold : v.state 0 = Pair.initial B)
    (k : Nat) : (Accepts v k ↔ k ≤ i) ∧
      (Extendible B (tape v.offer k) (v.state k) ↔ k ≤ i) := by
  have iffAt : Accepts v k ↔ k ≤ i := by
    refine ⟨?_,past e.first⟩
    intro ok
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨p,le,same⟩ := ok c i lt d s t e.asked
    exact e.absent p le (same.trans e.amount)
  exact ⟨iffAt,(feasible cold k).trans iffAt⟩

#assert_proof_axioms firstMissing
#assert_proof_axioms Missing.keep
#assert_proof_axioms Missing.position
#assert_proof_axioms Missing.gap
#assert_proof_axioms Missing.threshold
end Q1.Progress.Native.Joint.Endpoint
