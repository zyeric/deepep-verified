import DAny
import DSilent

/-! A single completed backed prefix is enough for every cut on this
particular trajectory. RC can independently choose its own common cut. -/
namespace Q1.Progress.Output.Dispatch.Entrance
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2750000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)

theorem fromPrefix (supply : Q1.Progress.Evening.Provider v n) (done : v.Finished n) :
    ReadyAt u fit v :=
  scheduled u fit supply.cold (terminalFair done.complete) (fun k =>
    Q1.Progress.Evening.provide supply.cold (Closed.every supply done.complete k))

theorem fromHistory (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (values : Q1.Progress.Evening.Backed v n)
    (history : ∀ k, Viability.PairTest .history v (fun _ _ => true) k) :
    ReadyAt u fit v :=
  fromPrefix u fit (Q1.Progress.Evening.provide cold
    ((monitored cold done.complete).mpr ⟨values,history⟩)) done

#assert_proof_axioms fromPrefix
#assert_proof_axioms fromHistory
#print axioms fromHistory
end Q1.Progress.Output.Dispatch.Entrance
