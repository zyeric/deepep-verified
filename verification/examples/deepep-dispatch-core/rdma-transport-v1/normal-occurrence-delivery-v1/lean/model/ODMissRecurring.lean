import ODMissPhaseCapacity

/-! Only versions that are still current at arbitrarily late reads of this
exact location require a witness. The witness may depend on the writer
and reader. It is not a deadline or a bound supplied for all lanes. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (AtRead monotone)
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000
variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
  {c : D} {w : Word} {l : L} {p q i j b : Nat}

def ReturnsAt (v : Pair.Trace B) (c : D) (w : Word) (l : L) (p : Nat) : Prop :=
  ∀ n, ∃ i, n ≤ i ∧ p ≤ i ∧ AtRead (v.channel c) i w l ∧
    w.value ((v.channel c).cut p) = w.value ((v.channel c).cut i)

def RecurringQuota (v : Pair.Trace B) : Prop :=
  ∀ c w l p, 0 < p → Written v (.put c w p) →
    ReturnsAt v c w l p → ∃ k, PhaseAt v c w l p k

theorem PhaseAt.enlarge (h : PhaseAt v c w l p b) (le : b ≤ j) : PhaseAt v c w l p j :=
  fun i pi eq ask miss => Nat.lt_of_lt_of_le (h i pi eq ask miss) (Nat.add_le_add_left le _)

theorem quota_of_posts (posts : PostCoverage v) : RecurringQuota v := by
  intro c w l p pos wr recurs
  have often : Often v c w l := by
    intro n
    obtain ⟨i,ge,_,ask,_⟩ := recurs n
    exact ⟨i,ge,ask⟩
  obtain ⟨n,tail⟩ := posts c w l often p pos wr
  refine ⟨n,?_⟩
  intro i _ _ ask fail
  have early := Nat.lt_of_not_ge (fun ge => fail (tail i ge ask))
  exact Nat.lt_of_le_of_lt (count_le _ i) (Nat.lt_of_lt_of_le early (Nat.le_add_left _ _))

theorem each_version (h : RecurringQuota v) (pos : 0 < p) (wr : Written v (.put c w p)) :
    ∃ k, PhaseAt v c w l p k := by
  by_cases again : ReturnsAt v c w l p
  · exact h c w l p pos wr again
  obtain ⟨n,no⟩ : ∃ n, ¬ ∃ i, n ≤ i ∧ p ≤ i ∧ AtRead (v.channel c) i w l ∧
      w.value ((v.channel c).cut p) = w.value ((v.channel c).cut i) :=
    Classical.not_forall.mp again
  refine ⟨n,?_⟩
  intro i pi eq ask _
  have early := Nat.lt_of_not_ge (fun ge => no ⟨i,ge,pi,ask,eq⟩)
  exact Nat.lt_of_le_of_lt (count_le _ i) (Nat.lt_of_lt_of_le early (Nat.le_add_left _ _))

theorem version_unique (wp : Written v (.put c w p)) (wq : Written v (.put c w q))
    (eq : w.value ((v.channel c).cut p) = w.value ((v.channel c).cut q)) : p = q := by
  rcases Nat.lt_trichotomy p q with lt | same | gt
  · exact False.elim ((Nat.ne_of_lt (wq.2 p lt)) eq)
  · exact same
  exact False.elim ((Nat.ne_of_lt (wp.2 q gt)) eq.symm)

theorem quota_by_value (h : RecurringQuota v) (c : D) (w : Word) (l : L) (d : Nat) :
    ∃ k, ∀ p, 0 < p → Written v (.put c w p) →
      w.value ((v.channel c).cut p) ≤ d → PhaseAt v c w l p k := by
  induction d with
  | zero =>
    refine ⟨0,?_⟩
    intro p pos wr small
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans small (Nat.zero_le _)) (wr.2 0 pos))
  | succ d ih =>
    obtain ⟨k,prior⟩ := ih
    by_cases newest : ∃ q, 0 < q ∧ Written v (.put c w q) ∧
        w.value ((v.channel c).cut q) = d+1
    · obtain ⟨q,pos,wr,eq⟩ := newest
      obtain ⟨extra,localQuota⟩ := each_version (l := l) h pos wr
      refine ⟨max k extra,?_⟩
      intro p hp wp small
      rcases Nat.lt_or_eq_of_le small with lt | same
      · exact (prior p hp wp (Nat.le_of_lt_succ lt)).enlarge (Nat.le_max_left _ _)
      have pq := version_unique wp wr (same.trans eq.symm)
      subst p
      exact localQuota.enlarge (Nat.le_max_right _ _)
    refine ⟨k,?_⟩
    intro p hp wp small
    exact prior p hp wp (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne small
      (fun eq => newest ⟨p,hp,wp,eq⟩)))

theorem per_reader (h : RecurringQuota v) (c : D) (w : Word) (l : L) :
    ∃ k, PositiveLimit v c w l k := by
  obtain ⟨k,cap⟩ := quota_by_value h c w l (wordCeiling (B.slice c) w)
  exact ⟨k,fun p pos wr => cap p pos wr (value_le_ceiling (v.channel c) w p)⟩

theorem quota_bounded (seed : SeedCoverage v) (h : RecurringQuota v) : Bounded v := by
  apply boundedOfPhases
  intro c w l
  obtain ⟨k,cap⟩ := per_reader h c w l
  exact ⟨0,k,cap.withSeed seed⟩

theorem quota_iff (seed : SeedCoverage v) : RecurringQuota v ↔ Bounded v :=
  ⟨quota_bounded seed,fun bd => quota_of_posts
    ((postCoverage_of_seed seed).mpr ((bounded_iff v).mp bd))⟩

theorem quota_retire (s : Stream v X) : RecurringQuota v ↔ RetireSources v X :=
  (quota_iff (SeedCoverage.ofHistory s.history)).trans (retire_iff s).symm

#assert_proof_axioms ReturnsAt
#assert_proof_axioms RecurringQuota
#assert_proof_axioms PhaseAt.enlarge
#assert_proof_axioms quota_of_posts
#assert_proof_axioms each_version
#assert_proof_axioms version_unique
#assert_proof_axioms quota_by_value
#assert_proof_axioms per_reader
#assert_proof_axioms quota_bounded
#assert_proof_axioms quota_iff
#assert_proof_axioms quota_retire
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
