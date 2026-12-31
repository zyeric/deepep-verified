import NWWholeRF
import NWBrokenGraph

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution Consistent)
open Pulse (Node)

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}

theorem signsIffRF (cold : v.state 0 = Pair.initial B)
    (ok : Consistent (allIssues v) (visible v X)) :
    AllSteps v X ↔ ∀ r, Observed v r → X.readsFrom r = (book v).readsFrom r := by
  exact ⟨fun guard => (streamIffWholeRF.mp ((streamIffWhole cold).mpr ⟨ok,guard⟩)).2,
    fun rf => ((streamIffWhole cold).mp (streamIffWholeRF.mpr ⟨ok,rf⟩)).2⟩

theorem checksWithoutValid (cold : v.state 0 = Pair.initial B) (log : Stream v X) :
    bad X ≠ X ∧ AllSteps v (bad X) ∧
    (∀ r, Observed v r → (bad X).readsFrom r = (book v).readsFrom r) ∧
    (∀ n, ¬ Consistent (issuer v n) (part v (bad X) n)) ∧ ¬ Stream v (bad X) := by
  obtain ⟨ok,edges⟩ := (streamIffWhole cold).mp log
  exact ⟨badNeOfWhole ok,allStepsBadIff.mpr edges,(streamIffWholeRF.mp log).2,
    fun n => notCutBad n,notStreamBad⟩

#assert_proof_axioms signsIffRF
#assert_proof_axioms checksWithoutValid
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
