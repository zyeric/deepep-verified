import DLagFrame
import DLagMeasure

/-! Isolate the DLagRejoin step of the lag example (D/negative leaf). -/
namespace Q1.Progress.Output.DispatchNegative.Lag
open Tapes (firstL lastL)
open Extra.Fifo (Cross once)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem interval (i : Nat) (lo : 18 ≤ i) (hi : i < 32) : IntervalStep early late i := by
  have bound : i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases bound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#assert_proof_axioms interval
#print axioms interval
end Q1.Progress.Output.DispatchNegative.Lag
