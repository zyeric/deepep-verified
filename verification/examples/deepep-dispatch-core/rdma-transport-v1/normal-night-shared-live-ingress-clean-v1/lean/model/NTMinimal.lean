import NTChoice

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
open _root_.W2.Mask
set_option maxHeartbeats 500000
variable {E A V : Type} {P : Program E A V} {X Z : Execution E V}
    {quiet : E → Prop} {N : E → Nat} {s : Nat → E → Prop} {a b c : E}

/-- Any requested subset of the compatible covers can be removed in
a single comparison, keeping even the incompatible-edge exclusions
and the original RF at every cut. -/
theorem unlink (d : Data P X quiet N) (past : ∀ k, Past X (s k))
    (cuts : ∀ k, Consistent (program P (s k)) (execution X (s k)))
    (drop : E → E → Prop) :
    let T := clipped (extend P X quiet N) s
    ∃ U, Consistent P U ∧ U.readsFrom=X.readsFrom ∧ U.readValue=X.readValue ∧
      U.coherence=X.coherence ∧ (∀ i j, X.cause i j → U.cause i j) ∧
      (∀ k, Past U (s k) ∧ Consistent (program P (s k)) (execution U (s k))) ∧
      (∀ i j, U.cause i j ↔ T.cause i j ∧ ¬(Next (Timely P quiet N s) i j ∧ drop i j)) ∧
      (∀ i j, Next (Timely P quiet N s) i j → (U.cause i j ↔ ¬drop i j)) := by
  intro T
  let R := fun i j => T.cause i j ∧ ¬(Next (Timely P quiet N s) i j ∧ drop i j)
  have prev (i j : E) (edge : X.cause i j) : R i j :=
    ⟨⟨old edge,compatibleCause past edge⟩,fun h => d.silent i j edge h.1.1.1.right⟩
  have ok : Consistent P T := canKeep d past
  have valid : Consistent P (Prune.withOrder T R) := by
    apply Prune.weaken ok (fun _ _ h => h.1)
    · intro i j k ij jk
      refine ⟨ok.causeTrans ij.1 jk.1,?_⟩
      intro hit
      have last := (timeAtQuiet d hit.1.1.1.right).mp jk.1
      exact hit.1.2 ⟨j,(timeAtQuiet d last.1.left).mp ij.1,last⟩
    · intro i j got
      exact prev i j (Prune.forced d.ok (x:=i) (y:=j) (got.elim Prune.Path.po Prune.Path.sync))
  refine ⟨_,valid,rfl,rfl,rfl,prev,fun k =>
    ⟨fun _ _ e => e.1.2 k,(exactRestriction valid).mpr ((exactRestriction d.ok).mp (cuts k))⟩,
    fun _ _ => Iff.rfl,?_⟩
  exact fun _ _ e => ⟨fun hit bad => hit.2 ⟨e,bad⟩,fun keep =>
    ⟨⟨added e.1.1,e.1.2⟩,fun h => keep h.2⟩⟩

/-- Characterize isolated removals among the compatible quiet pairs,
even if the challenger is allowed to change observations. -/
theorem exactLink (d : Data P X quiet N) (past : ∀ k, Past X (s k))
    (cuts : ∀ k, Consistent (program P (s k)) (execution X (s k)))
    (edge : Timely P quiet N s a b) :
    (∃ U, Consistent P U ∧ ¬U.cause a b ∧
      ∀ i j, Timely P quiet N s i j → ¬(i=a ∧ j=b) → U.cause i j) ↔
    Next (Timely P quiet N s) a b := by
  constructor
  · rintro ⟨U,ok,missing,keep⟩
    refine ⟨edge,?_⟩
    rintro ⟨m,l,r⟩
    apply missing
    apply ok.causeTrans (keep a m l ?_) (keep m b r ?_)
    · rintro ⟨_,rfl⟩
      exact r.1.irrefl
    · rintro ⟨rfl,_⟩
      exact l.1.irrefl
  intro near
  obtain ⟨U,ok,_,_,_,_,_,rule,links⟩ := unlink d past cuts (fun i j => i=a ∧ j=b)
  exact ⟨U,ok,fun hit => (links a b near).mp hit ⟨rfl,rfl⟩,fun i j e ne =>
    (rule i j).mpr ⟨⟨added e.1,e.2⟩,fun p => ne p.2⟩⟩

#assert_proof_axioms unlink
#assert_proof_axioms exactLink
#print axioms exactLink
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
