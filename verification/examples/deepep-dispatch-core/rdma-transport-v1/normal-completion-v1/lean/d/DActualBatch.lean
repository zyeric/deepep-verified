import DBatch
import DProject

/-! Same terminal input table, different first batch. Each projection
is built from the original read histories and the same payload by the
actual exported constructor. -/
namespace Q1.Progress.Output.DispatchNegative.Now
open Tapes (left)
open _root_.Q1.Progress.Output.Dispatch (Provided)
set_option maxRecDepth 32768
set_option maxHeartbeats 2050000

theorem projected :
    ∃ n, Exact left n ∧ Exact together n ∧ table left n = table together n ∧
      ∃ (x : Provided left n a) (y : Provided together n a), Distinguishes x y :=
  customer (fun finish h rr => Output.Evening.project h.cold finish (Dispatch.payload a) small rr)

#assert_proof_axioms projected
#print axioms projected
end Q1.Progress.Output.DispatchNegative.Now
