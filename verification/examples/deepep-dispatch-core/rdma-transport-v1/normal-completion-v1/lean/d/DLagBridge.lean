import DLagInterval

/-! Isolate the DLagRejoin step of the lag example (D/negative leaf). -/
namespace Q1.Progress.Output.DispatchNegative.Lag
open Tapes (firstL lastL)
open Extra.Fifo (Cross once)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem coincide (v w : Pair.Trace launch)
    (start : v.state 0 = w.state 0)
    (picks : ∀ i, i ≠ 18 → i ≠ 19 → v.offer i = w.offer i)
    (valid : ∀ i, 18 ≤ i → i < 32 → IntervalStep v w i)
    (port : (v.state 32 0).endp 0 0 = (w.state 32 0).endp 0 0) :
    ∀ n, 32 ≤ n → v.state n = w.state n := by
  have first := before v w start (fun j lt => picks j (by omega) (by omega)) 18 (Nat.le_refl _)
  have second := outside v w first valid 32 (by decide) (Nat.le_refl _)
  intro n le
  induction le with
  | refl => exact glue _ _ second port
  | @step k lo ih =>
    have lower : 32 ≤ k := lo
    exact pushed (v := v) (w := w) (k := k) ih (picks k (by omega) (by omega))

#assert_proof_axioms coincide
end Q1.Progress.Output.DispatchNegative.Lag
