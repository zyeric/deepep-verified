import W2Transport
import DStrong

/-! Nonempty client with no free standing output, RF or graph premise. -/
namespace Q1.Progress.Output.Dispatch.W2
open CommVerify.DeepEP.Normal Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 4100000

theorem original :
    ∃ n, ∃ cut : Cut Wrap.v n, Fixed Wrap.v n ∧
    ∃ h : Q1.Progress.Evening.Provider Wrap.v n, ∃ a : Source Wrap.v n Wrap.input,
    Wrap.Witness h cut.done a ∧ ∃ q : Supplied Wrap.input Wrap.fits h cut.done,
      SameGraph Wrap.input Wrap.fits h cut.done a q ∧ Wrap.Confirmed q ∧ q.Indexed ∧ q.Public ∧
      reindex q h cut.done = q ∧
      ∀ m, ∃ p : Q1.Progress.Evening.Provider Wrap.v m, ∀ s : Wrap.v.Finished m,
        (reindex q p s).source.g = q.source.g ∧ q.Agree (reindex q p s) ∧
        (reindex q p s).Checked ∧ reindex (reindex q p s) h cut.done = q ∧
        ∀ k, ∀ r : Q1.Progress.Evening.Provider Wrap.v k, ∀ t : Wrap.v.Finished k,
          reindex (reindex q p s) r t = reindex q r t := by
  obtain ⟨n,cut,fixed,_,h,a,w,q,same,conf,idx,pub⟩ := Wrap.single
  refine ⟨n,cut,fixed,h,a,w,q,same,conf,idx,pub,identity q,?_⟩
  intro m
  let p := Q1.Progress.Evening.provide h.cold (Closed.every h cut.done.complete m)
  exact ⟨p,fun s => ⟨preserve q p s,q.agree _,(reindex q p s).checked,inverse q p s,
    fun _ r t => compose q p s r t⟩⟩

#assert_proof_axioms original
#print axioms original
end Q1.Progress.Output.Dispatch.W2
