import EAProgress

/-! A stricter provider for consumers that need every actual word, even
when the corresponding request is not part of a projected F2 frame. -/
namespace Q1.Progress.Evening
open CreditBridge CreditBridge.Lift Viability
variable {a : Input} {u : Run a} {l : Launch} {v w : Pair.Trace l} {d c : D} {i n : Nat}

def FullStep (v : Pair.Trace l) (i : Nat) :=
  ∀ c, Historical (v.channel c) i ∧ ∀ d, ¬SplitAtLast (v.channel c) d i

def Full (v : Pair.Trace l) (n : Nat) := ∀ i, i < n → FullStep v i

theorem full_step (init : v.state 0 = Pair.initial l) (ok : Reach v i)
    (step : FullStep v i) : Guard v i :=
  fun c d => (local_iff (congrFun init c) (fun j lt => ok j lt c d)).mpr
    ⟨of_history (step c).1 d,(step c).2 d⟩

theorem full_iff (init : v.state 0 = Pair.initial l) (n : Nat) :
    Full v n ↔ Reach v n ∧ Backed v n := by
  constructor
  · intro h
    refine ⟨?_,fun c i hi => (h i hi c).1⟩
    induction n with
    | zero => exact fun i lt => False.elim (Nat.not_lt_zero _ lt)
    | succ n ih =>
      have before := ih (fun i hi => h i (by omega))
      exact (snoc v n).mpr ⟨before,full_step init before (h n (Nat.lt_succ_self _))⟩
  · exact fun h i hi c => ⟨h.2 c i hi,fun d => (h.1 i hi c d).2⟩

theorem full_current (init : v.state 0 = Pair.initial l) (h : Current v n) :
    Full v n := by
  intro i lt c
  refine ⟨h.backed c i lt,?_⟩
  rintro d ⟨_,_,_,bad⟩
  apply bad
  apply Together.compatible
  apply together _ _ (congrFun init c)
  intro j hj _ x y r
  rw [h c j (by omega)]
  rfl

theorem transport (same : PairedSame v w n) (h : Backed v n) : Backed w n := by
  intro c i lt word lane ask
  have s := same.channel c
  unfold AtRead at ask
  rw [←s.state (Nat.le_of_lt lt),←s.site lt] at ask
  obtain ⟨j,le,eq⟩ := h c i lt word lane ask
  refine ⟨j,le,?_⟩
  rw [←s.values lt,Run.cut,←s.state (Nat.le_trans le (Nat.le_of_lt lt))]
  exact eq

theorem carry (same : PairedSame v w n) (h : Backed v n)
    (later : ∀ c i, n ≤ i → Historical (w.channel c) i) (k) : Backed w k := by
  intro c i _ word lane ask
  by_cases lt : i < n
  · exact transport same h c i lt word lane ask
  exact later c i (by omega) word lane ask

theorem full_maximal (init : v.state 0 = Pair.initial l) (n) :
    Full v n ↔ ∃ w, PairedSame v w n ∧ w.Fair ∧ Streams w ∧ ∀ j, Backed w j := by
  rw [full_iff init]
  constructor
  · rintro ⟨ok,history⟩
    obtain ⟨z,r,tail⟩ := extend init ok
    exact ⟨z,r.kept.same,r.fair,streams r.contract.cold r.allowed,carry r.kept.same history tail⟩
  · rintro ⟨z,same,fair,paths,history⟩
    exact ⟨(maximal init n).mpr ⟨z,same,fair,paths⟩,
      transport ⟨same.1.symm,fun i hi => (same.2 i hi).symm⟩ (history n)⟩

theorem visible_iff (u : Run a) :
    u.Visible ↔ Eventually (Now u) := by
  refine ⟨fun vis => vis.fresh,?_⟩
  rintro ⟨n,tail⟩ word lane _
  exact ⟨n,fun i ge _ => by rw [show u.values i = _ from tail i ge]; rfl⟩

#assert_proof_axioms full_iff
#assert_proof_axioms full_current
#assert_proof_axioms full_maximal
#assert_proof_axioms visible_iff
end Q1.Progress.Evening
