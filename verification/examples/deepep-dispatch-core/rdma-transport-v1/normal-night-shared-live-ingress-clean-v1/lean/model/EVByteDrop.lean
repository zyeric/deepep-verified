import EVByteTighten
import PMPrune

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
variable {E A V : Type} {P : Program E A V} {X : Execution E V}
    {quiet : E → Prop} {N : E → Nat} {a b c : E}

def Cover (P : Program E A V) (quiet : E → Prop) (N : E → Nat) (a b : E) :=
  Local P quiet N a b ∧ ¬ ∃ m, Local P quiet N a m ∧ Local P quiet N m b

/-- Select any family of covers, ignoring the selector off the covers.
    This changes no other pair of the expanded causal relation. -/
def eraseCovers (P : Program E A V) (X : Execution E V) (quiet : E → Prop)
    (N : E → Nat) (drop : E → E → Prop) :=
  Prune.withOrder (extend P X quiet N) (fun i j =>
    (extend P X quiet N).cause i j ∧ ¬(Cover P quiet N i j ∧ drop i j))

theorem eraseOld (d : Data P X quiet N) (drop : E → E → Prop) (edge : X.cause a b) :
    (eraseCovers P X quiet N drop).cause a b :=
  ⟨old edge,fun cut => d.silent a b edge cut.1.1.right⟩

theorem eraseAt (drop : E → E → Prop) (hit : Cover P quiet N a b) :
    (eraseCovers P X quiet N drop).cause a b ↔ ¬drop a b :=
  ⟨fun edge del => edge.2 ⟨hit,del⟩,fun keep => ⟨added hit.1,fun pair => keep pair.2⟩⟩

theorem noMiddle (d : Data P X quiet N) (hit : Cover P quiet N a c)
    (ab : (extend P X quiet N).cause a b) (bc : (extend P X quiet N).cause b c) :
    False := by
  have last := (atQuiet d hit.1.right).mp bc
  exact hit.2 ⟨b,(atQuiet d last.left).mp ab,last⟩

theorem eraseTrans (d : Data P X quiet N) (drop : E → E → Prop)
    (ab : (eraseCovers P X quiet N drop).cause a b)
    (bc : (eraseCovers P X quiet N drop).cause b c) :
    (eraseCovers P X quiet N drop).cause a c :=
  ⟨trans d ab.1 bc.1,fun cut => noMiddle d cut.1 ab.1 bc.1⟩

theorem eraseConsistent (d : Data P X quiet N) (drop : E → E → Prop) :
    Consistent P (eraseCovers P X quiet N drop) := by
  apply Prune.weaken (r := (eraseCovers P X quiet N drop).cause) (consistent d) (fun _ _ edge => edge.1)
    (fun _ _ _ => eraseTrans d drop)
  intro i j step
  apply eraseOld d drop
  exact Prune.forced d.ok (step.elim Prune.Path.po Prune.Path.sync)

theorem eraseFacts (d : Data P X quiet N) (drop : E → E → Prop) :
    let Z := eraseCovers P X quiet N drop
    Consistent P Z ∧ Z.readsFrom=X.readsFrom ∧ Z.readValue=X.readValue ∧
      Z.coherence=X.coherence ∧
      (∀ i j, X.cause i j → Z.cause i j) ∧
      (∀ i j, Z.cause i j ↔ (extend P X quiet N).cause i j ∧
        ¬(Cover P quiet N i j ∧ drop i j)) ∧
      (∀ i j, Cover P quiet N i j → (Z.cause i j ↔ ¬drop i j)) := by
  exact ⟨eraseConsistent d drop,rfl,rfl,rfl,fun _ _ => eraseOld d drop,
    fun _ _ => Iff.rfl,fun _ _ => eraseAt drop⟩

/-- Conversely, if every other expanded cause must survive, only a cover
    can be removed. This necessity does not constrain the new RF. -/
theorem isolatedIff (d : Data P X quiet N) (step : Local P quiet N a b) :
    (∃ Z : Execution E V, Consistent P Z ∧ ¬Z.cause a b ∧
      ∀ i j, (extend P X quiet N).cause i j → ¬(i=a ∧ j=b) → Z.cause i j) ↔
    Cover P quiet N a b := by
  constructor
  · rintro ⟨Z,ok,missing,keep⟩
    refine ⟨step,?_⟩
    rintro ⟨m,first,last⟩
    apply missing
    apply ok.causeTrans (keep a m (added first) ?_) (keep m b (added last) ?_)
    · rintro ⟨_,eq⟩
      subst m
      exact last.irrefl
    · rintro ⟨eq,_⟩
      subst m
      exact first.irrefl
  · intro cover
    let drop := fun i j => i=a ∧ j=b
    exact ⟨_,eraseConsistent d drop,fun edge => edge.2 ⟨cover,rfl,rfl⟩,
      fun _ _ edge ne => ⟨edge,fun pair => ne pair.2⟩⟩

#assert_proof_axioms eraseOld
#assert_proof_axioms eraseAt
#assert_proof_axioms noMiddle
#assert_proof_axioms eraseTrans
#assert_proof_axioms eraseConsistent
#assert_proof_axioms eraseFacts
#assert_proof_axioms isolatedIff
#print axioms eraseFacts
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
