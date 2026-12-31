import AMOrder

/-! Partition addresses into ordinary cells and a designated set of sinks.
Keep all original edges except exits from sinks. Another candidate also
orders every ordinary cell before every sink, regardless of the old clock.
Both changes preserve the entire same-address cause relation. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Program Execution Consistent)
set_option maxHeartbeats 1500000

variable {E A V : Type} (P : Program E A V) (side : A → Prop)

def keepPO (i j : E) : Prop :=
  P.programOrder i j ∧ (side (P.address i) → side (P.address j))

def prune (X : Execution E V) : Execution E V :=
  recause X fun i j => X.cause i j ∧ (side (P.address i) → side (P.address j))

def promote (X : Execution E V) : Execution E V :=
  recause X fun i j => (prune P side X).cause i j ∨ (¬ side (P.address i) ∧ side (P.address j))

theorem local_keep : ∀ i j, localOrder P i j → keepPO P side i j :=
  fun _ _ e => ⟨e.1,fun a => (congrArg side e.2.1).mp a⟩

theorem same_cell (X : Execution E V) {i j : E} (eq : P.address i = P.address j) :
    ((prune P side X).cause i j ↔ X.cause i j) ∧
    ((promote P side X).cause i j ↔ X.cause i j) := by
  have same : (prune P side X).cause i j ↔ X.cause i j :=
    ⟨fun e => e.1,fun e => ⟨e,fun a => (congrArg side eq).mp a⟩⟩
  refine ⟨same,?_,fun e => .inl (same.mpr e)⟩
  rintro (e|opposite)
  · exact same.mp e
  exact False.elim (opposite.1 ((congrArg side eq).mpr opposite.2))

variable {P side} {X : Execution E V} {R : E → E → Prop}

theorem prune_ok (ok : Consistent P X) (sub : ∀ i j, R i j → keepPO P side i j) :
    Consistent (ordered P R) (prune P side X) := by
  have good : Consistent (ordered P R) X := weaken (fun i j e => (sub i j e).1) ok
  unfold prune
  apply recause_ok good
  · exact fun i j e => ⟨ok.programOrderCausal (sub i j e).1,(sub i j e).2⟩
  · exact fun _ _ e eq => ⟨e,fun a => (congrArg side eq).mp a⟩
  · exact fun l r => ⟨ok.causeTrans l.1 r.1,fun a => r.2 (l.2 a)⟩
  · exact fun i e => ok.causeIrrefl i e.1
  exact fun _ _ e _ => e.1

theorem promote_ok (ok : Consistent P X) (sub : ∀ i j, R i j → keepPO P side i j) :
    Consistent (ordered P R) (promote P side X) := by
  have small := prune_ok ok sub
  have good : Consistent (ordered P R) X := weaken (fun i j e => (sub i j e).1) ok
  unfold promote
  apply recause_ok good
  · exact fun _ _ e => .inl (small.programOrderCausal e)
  · exact fun _ _ e eq => .inl ((same_cell P side X eq).1.mpr e)
  · rintro i j k (l|l) (r|r)
    · exact .inl (small.causeTrans l r)
    · exact .inr ⟨fun a => r.1 (l.2 a),r.2⟩
    · exact .inr ⟨l.1,r.2 l.2⟩
    exact False.elim (r.1 l.2)
  · rintro i (e|e)
    · exact small.causeIrrefl i e
    exact e.1 e.2
  exact fun _ _ e conflict0 => (same_cell P side X conflict0.1).2.mp e

#assert_proof_axioms local_keep
#assert_proof_axioms same_cell
#assert_proof_axioms prune_ok
#assert_proof_axioms promote_ok
end Q1.Progress.Output.Dispatch.Late.Night.AM
