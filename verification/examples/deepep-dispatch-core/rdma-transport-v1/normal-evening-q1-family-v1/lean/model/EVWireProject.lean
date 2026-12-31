import EVMix

/-! Project an arbitrary consistent mixed cut to its data events.
An inactive RF argument may name a different summand. The projection
selects a dummy value only in that uninterpreted case. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
open CommVerify.EventGraph (Program Execution Consistent Communication)
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
variable {A B D E : Type} {P : Program A D Nat} {Q : Program B E Nat}
    {L : A → B → Prop} {R : B → A → Prop}
    {U : Nat → A → Prop} {V : Nat → B → Prop} {k : Nat}
    {T : Execution (A ⊕ B) Nat}

private def selectLeft (x : A) : A ⊕ B → A
  | .inl a => a
  | .inr _ => x

def dataPart (T : Execution (A ⊕ B) Nat) : Execution A Nat where
  readsFrom r := selectLeft r (T.readsFrom (.inl r))
  readValue r := T.readValue (.inl r)
  coherence a b := T.coherence (.inl a) (.inl b)
  cause a b := T.cause (.inl a) (.inl b)

local notation "mp0" => _root_.W2.Mask.program
local notation "mixedP" => mp0 (program P Q L R) (live U V k)
local notation "dataP" => mp0 P (U k)

theorem dataOrigin (ok : Consistent mixedP T) {r : A} (rd : (dataP).access r = .read) :
    T.readsFrom (.inl r) = .inl ((dataPart T).readsFrom r) := by
  have loc := ok.rfSameAddress (r := .inl r) rd
  change T.readsFrom (.inl r) = .inl (selectLeft r (T.readsFrom (.inl r)))
  cases eq : T.readsFrom (.inl r) with
  | inl => rfl
  | inr =>
    rw [eq] at loc
    cases loc

theorem dataConsistent (ok : Consistent mixedP T) : Consistent dataP (dataPart T) := by
  refine ⟨?_,?_,?_,fun {a b} => ok.programOrderCausal (a := .inl a) (b := .inl b),
    ?_,fun {a b c} => ok.causeTrans (a := .inl a) (b := .inl b) (c := .inl c),
    fun a => ok.causeIrrefl (.inl a),?_,
    fun {a b c} => ok.coherenceTrans (a := .inl a) (b := .inl b) (c := .inl c),
    fun a => ok.coherenceIrrefl (.inl a),?_,?_,?_,?_⟩
  · intro r rd
    have wr := ok.rfIsWrite (r := .inl r) rd
    rw [dataOrigin ok rd] at wr
    exact wr
  · intro r rd
    have loc := ok.rfSameAddress (r := .inl r) rd
    rw [dataOrigin ok rd] at loc
    exact Sum.inl.inj loc
  · intro r rd
    have val := ok.valueAgreement (r := .inl r) rd
    rw [dataOrigin ok rd] at val
    exact val
  · intro r rd rel acq scope
    have syn := ok.directSyncCausal (r := .inl r) rd
    rw [dataOrigin ok rd] at syn
    exact syn rel acq scope
  · intro a b co
    have typed := ok.coherenceTyped (a := .inl a) (b := .inl b) co
    exact ⟨typed.1,typed.2.1,Sum.inl.inj typed.2.2⟩
  · intro a b wa wb loc diff
    exact ok.coherenceTotal (a := .inl a) (b := .inl b) wa wb (congrArg Sum.inl loc)
      (fun eq => diff (Sum.inl.inj eq))
  · intro a b wa wb loc prior0
    exact ok.causalWritesCoherent (a := .inl a) (b := .inl b) wa wb
      (congrArg Sum.inl loc) prior0
  · intro a b wa wb loc init later
    exact ok.initializationCoherent (a := .inl a) (b := .inl b) wa wb
      (congrArg Sum.inl loc) init later
  intro a b prior0 comm
  apply ok.noCommunicationCycle (a := .inl a) (b := .inl b) prior0
  cases comm with
  | readsFrom rd =>
    have edge : Communication mixedP T (T.readsFrom (.inl a)) (.inl a) := .readsFrom rd
    rw [dataOrigin ok rd] at edge
    exact edge
  | fromRead rd co =>
    refine .fromRead rd ?_
    rw [dataOrigin ok rd]
    exact co

#assert_proof_axioms dataOrigin
#assert_proof_axioms dataConsistent
#print axioms dataConsistent
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
