import DLagMeasure

/-! Isolate the DLagRows step of the lag example (D/negative leaf). -/
namespace Q1.Progress.Output.DispatchNegative.Lag
open Tapes (firstL lastL)
open Extra.Fifo (Cross once)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem allRows {n : Nat} (le : 32 ≤ n) (d : D) (r : R) (e : Item) :
    Actual early d r n e ↔ Actual late d r n e := by
  have transfer {v w : Pair.Trace launch} (a : Actual v 0 0 32 firstL) (b : Actual v 0 0 32 lastL)
      (x : Actual w 0 0 32 firstL) (y : Actual w 0 0 32 lastL)
      (h : Actual v d r n e) : Actual w d r n e := by
    have flags : ∀ d : D, ∀ r : R,
        (launch.mask 0 d 0).val.testBit r.val = true → d = 0 ∧ r = 0 := by decide +kernel
    have ht : (e.key launch).2 < 1 := h.eligible.1
    have token : (e.key launch).2 = 0 := by omega
    obtain ⟨rfl,rfl⟩ := flags d r h.eligible.2
    rcases two (e.key launch).1 with s | s
    · have key : e.key launch = firstL.key launch := Prod.ext s token
      rw [h.byKey a key]
      exact survives x le
    · have key : e.key launch = lastL.key launch := Prod.ext s token
      rw [h.byKey b key]
      exact survives y le
  obtain ⟨a,b,x,y⟩ := actual
  exact ⟨transfer a b x y,transfer x y a b⟩

#assert_proof_axioms allRows
#print axioms allRows
end Q1.Progress.Output.DispatchNegative.Lag
