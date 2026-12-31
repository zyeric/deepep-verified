import BEndpoint

/-! A finite counterexample to equality at every clock. All continuations
of the very same tape, even unfair ones, have the same first loss. -/
namespace Q1.Progress.Native.Joint.Endpoint
open Trial (launch)
variable {v w y : Pair.Trace launch} {c : D} {s : S} {i : Nat}

theorem barrier (h : Contrast c s v w i)
    (kept : Realizes y (tape v.offer (i+2))) (n : Nat) :
    (Accepts y n ↔ n ≤ i+1) ∧
    (Extendible launch (tape y.offer n) (y.state n) ↔ n ≤ i+1) ∧
    (PipelineExact c s (y.state n c) ↔ n ≤ i+1) := by
  have base := h.bad.cold
  have eq := kept.keeps
  rw [tape_length] at eq
  have state := agrees kept.init base eq
  have both (d : D) : CommonPast (v.channel d) (y.channel d) (i+2) :=
    samePast base kept.init eq.symm d
  have yes : Accepts y n ↔ n ≤ i+1 := by
    constructor
    · intro ok
      apply Nat.le_of_not_gt
      intro late
      exact h.bad.unbacked ((both c).symm.backing (past ok late c))
    · intro le d
      have old := samePast h.other.safe.cold base h.other.matchTape d
      have before := old.backing (h.other.backed d (i+1))
      exact ((both d).earlier (i := n) (by omega)).backing (fun k lt =>
        before k (Nat.lt_of_lt_of_le lt le))
  refine ⟨yes,(feasible kept.init n).trans yes,?_⟩
  by_cases before : n ≤ i+1
  · rw [(state n (by omega)).2]
    exact h.last n
  have same := (state (i+2) (Nat.le_refl _)).2
  have packed : ((y.state (i+2) c).tx s).packed 4 = true := by rw [same]; exact h.bad.reuse.2
  have bad : ((y.state (i+2) c).tx s).cache 0 (Input.warp 4) = 1 := by
    rw [same]; exact (h.bad.persistent _ (Nat.le_refl _)).1
  have stuck : ((y.state n c).tx s).cache 0 (Input.warp 4) = 1 :=
    (Trial.fixedCache (y.channel c) packed bad n (by omega)).2
  refine iff_of_false ?_ before
  rintro ⟨z,fs,run,sameRead⟩
  exact noIntermediate (CreditBridge.layout (launch.slice c) c 0).1 (Nat.le_refl 2)
    (ForwardCredit.Pipeline.project run).1 s _ (sameRead.trans stuck)

structure Boundary (c : D) (s : S) (v w : Pair.Trace launch) (i : Nat) : Prop where
  original : Contrast c s v w i
  accepted : ∀ n, Extendible launch (tape w.offer n) (w.state n)
  paid : PrefixResult launch (tape v.offer (i+2)) (v.state (i+2))
  safe : ∀ y : Pair.Trace launch, Realizes y (tape v.offer (i+2)) →
    (∀ n, AtTime y n) ∧ (y.Fair → Eventually (CompleteHistory y))
  lost : ∀ y : Pair.Trace launch, Realizes y (tape v.offer (i+2)) → ∀ n,
    (Accepts y n ↔ n ≤ i+1) ∧
    (Extendible launch (tape y.offer n) (y.state n) ↔ n ≤ i+1) ∧
    (PipelineExact c s (y.state n c) ↔ n ≤ i+1)

theorem boundary (h : Contrast c s v w i) : Boundary c s v w i :=
  ⟨h,fun n => (feasible h.other.safe.cold n).mpr (fun d => h.other.backed d n),
    (atPrefix v h.bad.cold _).1,fun g real =>
      ⟨safeAt g real.init,fun fair => ((combined g real.init).2.2 fair).2⟩,
    fun _ real => barrier h real⟩

theorem existsBoundary (c : D) (s : S) : ∃ v w i, Boundary c s v w i := by
  obtain ⟨v,w,i,h⟩ := contrast c s
  exact ⟨v,w,i,boundary h⟩

#assert_proof_axioms barrier
#assert_proof_axioms boundary
#assert_proof_axioms existsBoundary
end Q1.Progress.Native.Joint.Endpoint
