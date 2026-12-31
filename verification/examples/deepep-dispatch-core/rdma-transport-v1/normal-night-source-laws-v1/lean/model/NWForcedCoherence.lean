import NWWholeRF

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Backed)
open Pulse (Node Reads Writes key number clock source)

set_option maxRecDepth 16384
set_option maxHeartbeats 5600000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat} {a b r : Node}

theorem writtenEqual (wa : Written v a) (wb : Written v b) (addr : key a = key b)
    (eq : clock a = clock b) : a = b := by
  cases a with
  | get => exact False.elim wa
  | put c w i =>
    cases b with
    | get => exact False.elim wb
    | put d z j =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj addr
      exact congrArg (Node.put c w) eq

theorem beforeCoherence (ok : Consistent (allIssues v) (visible v X))
    (wa : Written v a) (wb : Written v b) (addr : key a = key b)
    (lt : clock a < clock b) : (visible v X).coherence a b := by
  by_cases init : clock a = 0
  · exact ok.initializationCoherent (allWrite.mpr wa) (allWrite.mpr wb) addr init
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
  exact ok.causalWritesCoherent (allWrite.mpr wa) (allWrite.mpr wb) addr
    (ok.programOrderCausal ⟨wa,wb,addr,Nat.pos_of_ne_zero init,lt⟩)

/-- No history, read value, or initial-state premise is required.
All coherence edges on the active subgraph are forced. -/
theorem forcedCoherence (ok : Consistent (allIssues v) (visible v X)) :
    (visible v X).coherence = (book v).coherence := by
  funext a b
  apply propext
  constructor
  · intro h
    obtain ⟨wa,wb,addr⟩ := ok.coherenceTyped h
    have u := allWrite.mp wa
    have v' := allWrite.mp wb
    refine ⟨u,v',addr,?_⟩
    apply Nat.lt_of_not_ge
    intro rev
    rcases Nat.eq_or_lt_of_le rev with eq | lt
    · have e := writtenEqual u v' addr eq.symm
      subst b
      exact ok.coherenceIrrefl a h
    exact ok.coherenceIrrefl a (ok.coherenceTrans h
      (beforeCoherence ok v' u addr.symm lt))
  rintro ⟨wa,wb,addr,lt⟩
  exact beforeCoherence ok wa wb addr lt

/-- Data fields matter only on actual reads and coherence on active pairs. -/
structure Matches (v : Pair.Trace B) (X : Execution Node Nat) : Prop where
  read : ∀ r, Observed v r → X.readsFrom r = source v r
  value : ∀ r, Observed v r → X.readValue r = number v r
  writes : (visible v X).coherence = (book v).coherence

theorem forcedFields (s : Stream v X) : Matches v X := by
  obtain ⟨ok,rf⟩ := streamIffWholeRF.mp s
  refine ⟨rf,?_,forcedCoherence ok⟩
  intro r rd
  exact (s.tape (clock r)).sampled r rd

#assert_proof_axioms writtenEqual
#assert_proof_axioms beforeCoherence
#assert_proof_axioms forcedCoherence
#assert_proof_axioms forcedFields
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
