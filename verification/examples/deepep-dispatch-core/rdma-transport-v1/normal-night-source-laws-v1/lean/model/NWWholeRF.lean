import NWAllCuts
import NWLookupSelf

/-! A single graph at all actual accesses. Agreement with the native
writer of each read already excludes future or absent sources. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution Consistent)
open Pulse (Node Reads Writes clock)

set_option maxRecDepth 16384
set_option maxHeartbeats 4800000
variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}

theorem streamIffWholeRF :
    Stream v X ↔ Consistent (allIssues v) (visible v X) ∧
      ∀ r, Observed v r → X.readsFrom r = (book v).readsFrom r := by
  constructor
  · intro s
    exact ⟨(allCutsIffRetained.mp s.cuts).1, fun r rd =>
      (tapeIffTypedBookRF.mp (s.tape (clock r))).2 r rd⟩
  · rintro ⟨ok,matchAt⟩
    apply stream_iff_cofinalTape.mpr
    intro n
    have localRF : ∀ r, Reads v n r → X.readsFrom r = (book v).readsFrom r :=
      fun r rd => matchAt r (readAt.mp rd).2
    have safe : ∀ r, Reads v n r → X.readsFrom r ≠ r := by
      intro r rd eq
      have seen := (readAt.mp rd).2
      have wr : Written v (X.readsFrom r) := allWrite.mp (ok.rfIsWrite (allRead.mpr seen))
      rw [eq] at wr
      exact Pulse.disjoint wr seen
    have hist := historyOfMatchingRF safe localRF
    refine ⟨n,Nat.le_refl _,tapeIffTypedBookRF.mpr ⟨(consistentIffRetained ok).mpr ?_, localRF⟩⟩
    intro r rd
    rw [localRF r rd]
    have wr : Writes v n ((book v).readsFrom r) := (Pulse.backed hist rd).1
    exact (writeAt.mp wr).1

#assert_proof_axioms streamIffWholeRF

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
