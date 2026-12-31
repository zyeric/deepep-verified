import NWPrefixForces
import NWAfterTape

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Backed)
open Pulse (Node Reads Writes key number clock source)

set_option maxRecDepth 16384
set_option maxHeartbeats 5600000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat} {a b r : Node}

variable {n : Nat}

theorem tapeOfCutBounds (data : MatchesAt v n X) (h : BoundsAt v n X) :
    Tape v n (part v X n) := by
  have ref : Consistent (issuer v n) (part v (book v) n) := by
    rw [bookAt]
    exact serialValid h.history
  have co := data.writes
  have rf (r : Node) (rd : (issuer v n).access r = .read) :
      (part v X n).readsFrom r = (part v (book v) n).readsFrom r :=
    data.read r (Pulse.rd.mp rd)
  refine ⟨?_,data.value⟩
  refine ⟨?_,?_,?_,?_,?_,h.trans,h.strict,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r rd
    rw [rf r rd]
    exact ref.rfIsWrite rd
  · intro r rd
    rw [rf r rd]
    exact ref.rfSameAddress rd
  · intro r rd
    rw [rf r rd]
    exact (data.value r (Pulse.rd.mp rd)).trans (ref.valueAgreement rd)
  · intro a b po
    obtain ⟨wa,wb,tag,pos,lt,_⟩ := po
    exact h.required (writeAt.mp wb).1
      (.inl ⟨(writeAt.mp wa).2,(writeAt.mp wb).2,tag,pos,lt⟩)
  · intro r rd _ _ _
    obtain ⟨le,read⟩ := readAt.mp (Pulse.rd.mp rd)
    exact h.required le (.inr ⟨read,.inl (rf r rd)⟩)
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
      ⟨edge.1,edge.2.1,h.allowed (writeAt.mp (Pulse.wr.mp wa)).2 loc edge⟩
  · intro a b wa wb loc init later
    rw [co]
    exact ref.initializationCoherent wa wb loc init later
  intro a b edge back
  cases back with
  | readsFrom rd =>
    obtain ⟨le,read⟩ := readAt.mp (Pulse.rd.mp rd)
    exact h.strict _ (h.trans edge (h.required le (.inr ⟨read,.inl (rf _ rd)⟩)))
  | fromRead rd newer =>
    rw [co,rf _ rd] at newer
    obtain ⟨_,wa,tag⟩ := ref.coherenceTyped newer
    have loc := tag.symm.trans (ref.rfSameAddress rd)
    exact ref.noOlderSource rd
      ⟨edge.1,edge.2.1,h.allowed (writeAt.mp (Pulse.wr.mp wa)).2 loc edge⟩ newer

theorem tapeIffCutBounds :
    Tape v n (part v X n) ↔ MatchesAt v n X ∧ BoundsAt v n X :=
  ⟨fun t => ⟨cutFields t,cutBounds t⟩,fun h => tapeOfCutBounds h.1 h.2⟩

/-- One supplied completed cut suffices. Minimality of n is irrelevant.
The client ODAtFinishTest uses Closed.stopped to discharge silence. -/
theorem streamIffFinishedBounds
    (silent : ∀ {a : Input} {x : World}, x.Sound a → Complete a (x.cut a) →
      ∀ l : L, ∀ s : Site, x.asks a l s = none)
    (done : v.Finished n) :
    Stream v X ↔ MatchesAt v n X ∧ BoundsAt v n X :=
  ⟨fun s => tapeIffCutBounds.mp (s.tape n),
    fun h => streamOfFinishedTape silent done (tapeIffCutBounds.mpr h)⟩

theorem cutBoundsPrefix {m : Nat} (le : m ≤ n) (d : MatchesAt v n X) (h : BoundsAt v n X) :
    MatchesAt v m X ∧ BoundsAt v m X :=
  tapeIffCutBounds.mp ((tapeOfCutBounds d h).atPrefix le)

#assert_proof_axioms tapeOfCutBounds
#assert_proof_axioms tapeIffCutBounds
#assert_proof_axioms streamIffFinishedBounds
#assert_proof_axioms cutBoundsPrefix
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
