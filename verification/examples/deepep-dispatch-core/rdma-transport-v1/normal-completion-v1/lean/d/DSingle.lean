import DEvening
import DConcrete
import DOnSite
import DReceipt

/-! The original public customer AND the supplied-graph entry, on the
same X, at one common cut. Existence picks the cut, full provider and
reference cells exactly once. -/
namespace Q1.Progress.Output.Dispatch.Wrap
open CommVerify.DeepEP.Normal Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 3100000

theorem single :
    ∃ n, ∃ cut : Cut v n, Fixed v n ∧
      (∀ k, Viability.PairTest .history v (fun _ _ => true) k) ∧
      ∃ h : Q1.Progress.Evening.Provider v n, ∃ a : Source v n input,
        Witness h cut.done a ∧ ∃ q : Supplied input fits h cut.done,
          Entrance.SameGraph input fits h cut.done a q ∧ Confirmed q ∧ q.Indexed ∧ q.Public := by
  obtain ⟨n,cut,fixed,hist,h,a,proof⟩ := dispatch
  obtain ⟨q,same⟩ := concrete input fits h cut.done a
  exact ⟨n,cut,fixed,hist,h,a,proof,q,same,confirm q,q.byKey,q.exported⟩

#assert_proof_axioms single
#print axioms single
end Q1.Progress.Output.Dispatch.Wrap
set_option maxRecDepth 65536
set_option maxHeartbeats 85000000
#dispatch_inventory
#dispatch_reach Q1.Progress.Output.Dispatch.Wrap.single
#dispatch_reach Q1.Progress.Output.Dispatch.Entrance.concrete
#dispatch_reach Q1.Progress.Output.Dispatch.Wrap.confirm
