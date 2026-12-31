import NWForcedCause

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Backed)
open Pulse (Node Reads Writes key number clock source)

set_option maxRecDepth 16384
set_option maxHeartbeats 5600000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat} {a b r : Node}

theorem ofBounds (data : Matches v X) (h : Bounds v X) : Stream v X := by
  have ref := (streamIffWholeRF.mp (bookStream h.history)).1
  have co : (visible v X).coherence = (visible v (book v)).coherence :=
    data.writes.trans (forcedCoherence ref).symm
  have rf (r : Node) (rd : (allIssues v).access r = .read) :
      (visible v X).readsFrom r = (visible v (book v)).readsFrom r :=
    data.read r (allRead.mp rd)
  refine streamIffWholeRF.mpr ⟨?_,data.read⟩
  refine ⟨?_,?_,?_,?_,?_,h.trans,h.strict,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r rd
    rw [rf r rd]
    exact ref.rfIsWrite rd
  · intro r rd
    rw [rf r rd]
    exact ref.rfSameAddress rd
  · intro r rd
    rw [rf r rd]
    exact (data.value r (allRead.mp rd)).trans (ref.valueAgreement rd)
  · intro a b po
    exact h.required (.inl po)
  · intro r rd _ _ _
    exact h.required (.inr ⟨allRead.mp rd,.inl (rf r rd)⟩)
  · intro a b edge
    rw [co] at edge
    exact ref.coherenceTyped edge
  · intro a b c left right
    rw [co] at left right ⊢
    exact ref.coherenceTrans left right
  · intro a
    rw [co]
    exact ref.coherenceIrrefl a
  · intro a b wa wb loc ne
    rw [co]
    exact ref.coherenceTotal wa wb loc ne
  · intro a b wa wb loc edge
    rw [co]
    exact ref.causalWritesCoherent wa wb loc
      ⟨edge.1,edge.2.1,h.allowed (allWrite.mp wa) loc edge⟩
  · intro a b wa wb loc init later
    rw [co]
    exact ref.initializationCoherent wa wb loc init later
  intro a b edge back
  cases back with
  | readsFrom rd =>
    exact h.strict _ (h.trans edge (h.required (.inr ⟨allRead.mp rd,.inl (rf _ rd)⟩)))
  | fromRead rd newer =>
    rw [co,rf _ rd] at newer
    obtain ⟨_,wa,tag⟩ := ref.coherenceTyped newer
    have loc := tag.symm.trans (ref.rfSameAddress rd)
    exact ref.noOlderSource rd
      ⟨edge.1,edge.2.1,h.allowed (allWrite.mp wa) loc edge⟩ newer

/-- The right hand side uses only the raw fields of the candidate
and the native polling history. It never assumes Consistent or Backed. -/
theorem streamIffBounds : Stream v X ↔ Matches v X ∧ Bounds v X :=
  ⟨fun s => ⟨forcedFields s,forcedCause s⟩,fun h => ofBounds h.1 h.2⟩

/-- The same-data requirement is independent of the cause relation. -/
theorem causeOnly {Y : Execution Node Nat} (s : Stream v X)
    (same : (∀ r, Observed v r → Y.readsFrom r = X.readsFrom r ∧ Y.readValue r = X.readValue r) ∧
      (visible v Y).coherence = (visible v X).coherence) :
    Stream v Y ↔ Bounds v Y := by
  refine ⟨forcedCause,fun h => ofBounds ?_ h⟩
  have fixed := forcedFields s
  exact ⟨fun r rd => (same.1 r rd).1.trans (fixed.read r rd),
    fun r rd => (same.1 r rd).2.trans (fixed.value r rd),same.2.trans fixed.writes⟩

#assert_proof_axioms ofBounds
#assert_proof_axioms streamIffBounds
#assert_proof_axioms causeOnly
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
