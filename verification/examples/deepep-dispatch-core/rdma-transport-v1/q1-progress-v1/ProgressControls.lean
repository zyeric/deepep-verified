import ProgressClients
import ProgressNegative

namespace Q1.Progress.Cases
open N9.ForwarderBatch (Step Event Continuation regressed_blocks_retirement)

/-- A reachable all-skip reader after its first two input records.
It is about to request the next tail of source zero. -/
def refilling := walk left filled (.deliver 0 0 :: List.replicate 13 (.run 0 4))

theorem toRefill : World.Reach left refilling := walk.reach contention.1 _

/-- Weakening just the cached-tail lower bound allows a real
ForwarderBatch edge to a permanently unretirable column. -/
theorem regressive :
    let cfg := left.cfg 0 4
    let f := (refilling.endp 0 4).owner
    let bad := f.polled (some 0)
    World.Reach left refilling ∧ f.reportValue 0 = 2 ∧ f.rdmaTail 0 = 2 ∧
    f.remaining 0 = 6 ∧ Step cfg f (.pollSource 0 (some 0)) bad ∧
    ¬ (Event.pollSource 0 (some 0)).nonRegressive f ∧
    (∀ y suffix, Continuation cfg bad y suffix → y.phase ≠ .retired) ∧
    (∀ x, World.Reach left x → (x.endp 0 4).owner ≠ bad) := by
  intro cfg f bad
  have edge : Step cfg f (.pollSource 0 (some 0)) bad :=
    by
      have candidate : f.candidate = 0 := by decide +kernel
      rw [← candidate]
      exact .poll (sample := some 0) (by decide +kernel) (by decide +kernel)
  have regressed : bad.rdmaTail 0 < bad.rdmaHead 0 := by decide +kernel
  have reached := ((World.valid toRefill).endp 0 4).reached.step ⟨_,edge⟩
  refine ⟨toRefill,by decide +kernel,by decide +kernel,by decide +kernel,edge,
    ?_,fun _ _ h => regressed_blocks_retirement reached h 0 regressed,?_⟩
  · change ¬ f.rdmaTail 0 ≤ 0
    decide +kernel
  · intro x hx eq
    have healthy := ((World.valid hx).endp 0 4).healthy 0
    rw [eq] at healthy
    exact Nat.not_lt_of_ge healthy regressed

/-- This ticket has space on domain one but not on zero. Admitting
independently would perform part of a token that cannot start. -/
theorem admissionPressure :
    let x := World.initial left
    let y := walk left x [.start 0 6]
    6 ∈ left.tokens 0 0 ∧ 6 ∈ left.tokens 1 0 ∧
    left.ticket 0 0 6 = 5 ∧ left.ticket 1 0 6 = 3 ∧
    (x.tx 0).prior left 0 6 ∧
    x.asks left 0 (.start 0 6) = some (.credit 0 0) ∧
    x.asks left 1 (.start 0 6) = none ∧
    World.Reach left y ∧ (y.tx 0).packed 6 = false ∧ y.ready 1 0 = 0 := by
  intro x y
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,walk.reach .initial _,by decide +kernel⟩

/-- Imported boundary checks. This bitmap is outside the proved
four-slot invariant. The receiver threshold is outside the D6 range. -/
theorem outside :
    DeepEPWindow32.originalShift (BitVec.allOnes 32)
        (DeepEPWindow32.advanceCount (BitVec.allOnes 32)) = none ∧
    CommVerify.Reachable (N9.Batching.Step N9.Batching.tooLate)
      N9.Batching.empty N9.Batching.stuck ∧
    N9.Batching.stuck.done < N9.Batching.tooLate.total ∧
    N9.Batching.stuck.done = N9.Batching.stuck.tail ∧
    ¬ (N9.Batching.stuck.tail + 2 ≤ 4 + N9.Batching.stuck.head) :=
  ⟨by decide +kernel,N9.Batching.thresholdFour⟩

#assert_proof_axioms DeepEPWindow32.masked_shift_counterexample
#assert_proof_axioms DeepEPWindow32.popcount_counterexample
#assert_proof_axioms regressive
#assert_proof_axioms admissionPressure
#assert_proof_axioms outside
end Q1.Progress.Cases
