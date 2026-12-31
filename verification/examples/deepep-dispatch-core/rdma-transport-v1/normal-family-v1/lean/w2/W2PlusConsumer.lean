import W2Client
import LWOutput

/-! The fixed W1 main1 consumer takes the result of reindex directly.
No copy of the consumer statement or its implementation. -/
namespace Q1.Progress.Output.Dispatch.W2.Consumer
open CommVerify.DeepEP.Normal Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    (q : Supplied u fit h done) (p : Q1.Progress.Evening.Provider v k) (stop : v.Finished k)

theorem atCutOf :
    (reindex q p stop).source.g = q.source.g ∧
    Late.OutputAt (reindex q p stop) ∧ q.Agree (reindex q p stop) ∧
    reindex (reindex q p stop) h done = q ∧
    ∀ d, ∀ x : Direct.Row v d k, ∀ f,
      q.source.g.x.readsFrom (DHost.sample (q.observers.host d) x f) =
        ((reindex q p stop).source.m d).writer x (.output f) := by
  have good := reuse q p stop
  exact ⟨preserve q p stop,Late.output _,good.2.1,inverse q p stop,
    fun d x f => (good.2.2 d x f).2⟩

theorem fromSingle :
    ∃ n, ∃ cut : Cut Wrap.v n, ∃ h : Q1.Progress.Evening.Provider Wrap.v n,
    ∃ a : Source Wrap.v n Wrap.input, Wrap.Witness h cut.done a ∧
    ∃ q : Supplied Wrap.input Wrap.fits h cut.done,
      SameGraph Wrap.input Wrap.fits h cut.done a q ∧ Wrap.Confirmed q ∧ Late.OutputAt q ∧
      ∀ k, ∃ p : Q1.Progress.Evening.Provider Wrap.v k, ∀ finish : Wrap.v.Finished k,
        Late.OutputAt (reindex q p finish) ∧ (reindex q p finish).source.g = q.source.g ∧
        ∀ d, ∀ x : Direct.Row Wrap.v d k, ∀ f,
          q.source.g.x.readsFrom (DHost.sample (q.observers.host d) x f) =
            ((reindex q p finish).source.m d).writer x (.output f) := by
  obtain ⟨n,cut,_,_,h,a,w,q,same,confirmed,_⟩ := Wrap.single
  refine ⟨n,cut,h,a,w,q,same,confirmed,Late.output q,?_⟩
  intro k
  let p := Q1.Progress.Evening.provide h.cold (Closed.every h cut.done.complete k)
  refine ⟨p,?_⟩
  intro finish
  obtain ⟨eq,result,_,_,rf⟩ := atCutOf q p finish
  exact ⟨result,eq,rf⟩

#assert_proof_axioms atCutOf
#assert_proof_axioms fromSingle
#print axioms fromSingle
end Q1.Progress.Output.Dispatch.W2.Consumer
