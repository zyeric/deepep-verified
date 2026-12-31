import NWNeedMinimum

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Backed)
open Pulse (Node Reads Writes key number clock source)

set_option maxRecDepth 16384
set_option maxHeartbeats 5600000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat} {a b r : Node}

variable {n : Nat}

structure MatchesAt (v : Pair.Trace B) (n : Nat) (X : Execution Node Nat) : Prop where
  read : ∀ r, Reads v n r → X.readsFrom r = source v r
  value : ∀ r, Reads v n r → X.readValue r = number v r
  writes : (part v X n).coherence = (part v (book v) n).coherence

structure BoundsAt (v : Pair.Trace B) (n : Nat) (X : Execution Node Nat) : Prop where
  trans : ∀ {a b c}, (part v X n).cause a b → (part v X n).cause b c → (part v X n).cause a c
  strict : ∀ a, ¬ (part v X n).cause a a
  required : ∀ {a b}, clock b ≤ n → Need v a b → (part v X n).cause a b
  allowed : ∀ {a b}, Written v a → key a = key b →
    (part v X n).cause a b → (book v).cause a b

theorem cutCoherence (ok : Consistent (issuer v n) (part v X n)) :
    (part v X n).coherence = (part v (book v) n).coherence := by
  funext a b
  apply propext
  constructor
  · intro edge
    obtain ⟨wa,wb,addr⟩ := ok.coherenceTyped edge
    have u := Pulse.wr.mp wa
    have v' := Pulse.wr.mp wb
    refine ⟨edge.1,edge.2.1,(writeAt.mp u).2,(writeAt.mp v').2,addr,?_⟩
    apply Nat.lt_of_not_ge
    intro rev
    rcases Nat.eq_or_lt_of_le rev with eq|lt
    · have e := Pulse.writerKey u v' addr eq.symm
      subst b
      exact ok.coherenceIrrefl a edge
    exact ok.coherenceIrrefl a (ok.coherenceTrans edge (chronology ok v' u addr.symm lt))
  rintro ⟨aa,bb,wa,wb,addr,lt⟩
  exact chronology ok (writeAt.mpr ⟨aa.1,wa⟩) (writeAt.mpr ⟨bb.1,wb⟩) addr lt

theorem cutFields (t : Tape v n (part v X n)) : MatchesAt v n X :=
  ⟨fun _ rd => (t.synchronizes rd).1, t.sampled, cutCoherence t.valid⟩

theorem cutBounds (t : Tape v n (part v X n)) : BoundsAt v n X := by
  have ok := t.valid
  have prior {x y : Node} (le : clock y ≤ n) (po : (allIssues v).programOrder x y) :
      (part v X n).cause x y := by
    obtain ⟨wa,wb,loc,pos,lt⟩ := po
    exact issued ok (writeAt.mpr ⟨Nat.le_trans (Nat.le_of_lt lt) le,wa⟩)
      (writeAt.mpr ⟨le,wb⟩) loc pos lt
  refine ⟨ok.causeTrans,ok.causeIrrefl,?_,?_⟩
  · rintro a b le (po|⟨rd,h⟩)
    · exact prior le po
    have sync := (t.synchronizes (readAt.mpr ⟨le,rd⟩)).2
    rcases h with eq|before
    · subst a
      exact sync
    exact ok.causeTrans (prior sync.1.1 before) sync
  intro a b wa loc edge
  have x : Writes v n a := writeAt.mpr ⟨edge.1.1,wa⟩
  refine ⟨wa,loc,?_⟩
  rcases edge.2.1.2 with wb|rd
  · have co := ok.causalWritesCoherent (Pulse.wr.mpr x) (Pulse.wr.mpr wb) loc edge
    rw [cutCoherence ok] at co
    exact .inl ⟨(writeAt.mp wb).2,co.2.2.2.2.2⟩
  exact .inr ⟨(readAt.mp rd).2,(t.anchor rd).2.2.2.2 a x loc edge⟩

theorem BoundsAt.history (h : BoundsAt v n X) : Backed v n := by
  apply historyIffNoSelf.mpr
  intro r rd eq
  apply h.strict r
  exact h.required (readAt.mp rd).1 (.inr ⟨(readAt.mp rd).2,.inl eq.symm⟩)

#assert_proof_axioms cutCoherence
#assert_proof_axioms cutFields
#assert_proof_axioms cutBounds
#assert_proof_axioms BoundsAt.history
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
