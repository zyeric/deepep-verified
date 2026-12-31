import LWScan
import EAMonitorArrays

/-! Materializing the two-channel book does not change the stop cut or
the decision. This statement covers any input and finite observation
budget, including no progress, a fault before the budget and zero. -/
namespace Q1.Progress.Output.Dispatch.Late.Online
open CommVerify.DeepEP.Normal
open Q1.Progress.Evening.Monitor.AllWords
open Timeout (Verdict inspect)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable {B : Launch} (v : Pair.Trace B)

def packedLoop (x : Dense.State B) (i : Nat) : Nat → Nat × Verdict
  | 0 => (i,inspect x.toCursor)
  | n+1 => if inspect x.toCursor = .pending then
      packedLoop (Dense.update x (v.offer i)) (i+1) n
    else (i,inspect x.toCursor)

def packed (fuel : Nat) := packedLoop v (Dense.initial B) 0 fuel

theorem loop_eq (x : Dense.State B) (i fuel : Nat) :
    packedLoop v x i fuel = loop v x.toCursor i fuel := by
  induction fuel generalizing x i with
  | zero => rfl
  | succ n ih =>
    rw [packedLoop,loop]
    split
    · rw [ih,Dense.update_eq]
    · rfl

theorem packed_eq (fuel : Nat) : packed v fuel = scan v fuel := by
  rw [packed,loop_eq,Dense.initial_eq,scan]

variable {v} (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)

theorem checked (cold : v.state 0 = Pair.initial B) (fuel : Nat) :
    Decision u fit v fuel (packed v fuel) := by
  rw [packed_eq]
  exact decideAt u fit cold fuel

#assert_proof_axioms loop_eq
#assert_proof_axioms packed_eq
#assert_proof_axioms checked
#print axioms checked
end Q1.Progress.Output.Dispatch.Late.Online
