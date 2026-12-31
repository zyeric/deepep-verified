import DLagBridge

/-! Isolate the DLagRejoin step of the lag example (D/negative leaf). -/
namespace Q1.Progress.Output.DispatchNegative.Lag
open Tapes (firstL lastL)
open Extra.Fifo (Cross once)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000


def Agrees (v w : Pair.Trace launch) := ∀ n, 32 ≤ n → v.state n = w.state n

theorem onward : Agrees early late :=
  coincide early late (Eq.refl (Pair.initial launch)) choices interval affectedEndpoint

#assert_proof_axioms onward
#print axioms onward
end Q1.Progress.Output.DispatchNegative.Lag
