import NWForcedCoherence

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Backed)
open Pulse (Node Reads Writes key number clock source)

set_option maxRecDepth 16384
set_option maxHeartbeats 5600000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat} {a b r : Node}

def Need (v : Pair.Trace B) (a b : Node) : Prop :=
  (allIssues v).programOrder a b ∨
    (Observed v b ∧ (a = source v b ∨ (allIssues v).programOrder a (source v b)))

structure Bounds (v : Pair.Trace B) (X : Execution Node Nat) : Prop where
  trans : ∀ {a b c}, (visible v X).cause a b → (visible v X).cause b c → (visible v X).cause a c
  strict : ∀ a, ¬ (visible v X).cause a a
  required : ∀ {a b}, Need v a b → (visible v X).cause a b
  allowed : ∀ {a b}, Written v a → key a = key b →
    (visible v X).cause a b → (book v).cause a b

theorem sourceCause (s : Stream v X) (rd : Observed v r) :
    (visible v X).cause (source v r) r := by
  have ok := (streamIffWholeRF.mp s).1
  have read := allRead.mpr rd
  have sync := ok.directSyncCausal read (allWrite.mp (ok.rfIsWrite read)) rd (ok.rfSameAddress read)
  change (visible v X).cause (X.readsFrom r) r at sync
  rw [(forcedFields s).read r rd] at sync
  exact sync

theorem forcedCause (s : Stream v X) : Bounds v X := by
  have ok := (streamIffWholeRF.mp s).1
  refine ⟨ok.causeTrans,ok.causeIrrefl,?_,?_⟩
  · rintro a b (po|⟨rd,h⟩)
    · exact ok.programOrderCausal po
    rcases h with eq|earlier
    · subst a
      exact sourceCause s rd
    exact ok.causeTrans (ok.programOrderCausal earlier) (sourceCause s rd)
  intro a b wa loc edge
  refine ⟨wa,loc,?_⟩
  rcases edge.2.1 with wb|rd
  · have co := ok.causalWritesCoherent (allWrite.mpr wa) (allWrite.mpr wb) loc edge
    rw [(forcedFields s).writes] at co
    exact .inl ⟨wb,co.2.2.2⟩
  refine .inr ⟨rd,Nat.le_of_not_gt ?_⟩
  intro gt
  have read := allRead.mpr rd
  have ws : Written v (X.readsFrom b) := allWrite.mp (ok.rfIsWrite read)
  have tag : key (X.readsFrom b) = key b := ok.rfSameAddress read
  apply ok.noOlderSource read edge
  apply beforeCoherence ok ws wa (tag.trans loc.symm)
  rw [(forcedFields s).read b rd]
  exact gt

/-- The edge from the native source detects the failed-lookup sentinel:
a strict relation cannot contain this edge if the load is its own source. -/
theorem Bounds.history (h : Bounds v X) (n : Nat) : Backed v n := by
  apply historyIffNoSelf.mpr
  intro r rd eq
  apply h.strict r
  exact h.required (.inr ⟨(readAt.mp rd).2,.inl eq.symm⟩)

#assert_proof_axioms sourceCause
#assert_proof_axioms forcedCause
#assert_proof_axioms Bounds.history
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
