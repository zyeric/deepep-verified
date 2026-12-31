import EVByteDrop
import EVByteMask

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

open _root_.W2.Mask
variable {E A V : Type} {P : Program E A V} {X Z : Execution E V}
    {quiet : E → Prop} {N : E → Nat} {s : Nat → E → Prop}
    {a b : E}

/-- Keep the fixed schedule instead of moving any event. Test all cut
    memberships on the actual endpoints, including transitive pairs. -/
def compatible (s : Nat → E → Prop) (a b : E) : Prop := ∀ k, s k b → s k a

def clipped (X : Execution E V) (s : Nat → E → Prop) : Execution E V :=
  Prune.withOrder X (fun i j => X.cause i j ∧ compatible s i j)

theorem compatibleCause (all : ∀ k, Past X (s k)) (edge : X.cause a b) :
    compatible s a b := fun k => all k a b edge

theorem clippedPast (X : Execution E V) (s : Nat → E → Prop) (k : Nat) :
    Past (clipped X s) (s k) :=
  fun _ _ edge => edge.2 k

theorem largest (all : ∀ k, Past Z (s k)) :
    (∀ a b, Z.cause a b → (clipped X s).cause a b) ↔
    ∀ a b, Z.cause a b → X.cause a b :=
  ⟨fun f i j h => (f i j h).1,fun f i j h => ⟨f i j h,compatibleCause all h⟩⟩

theorem canKeep (d : Data P X quiet N) (all : ∀ k, Past X (s k)) :
    Consistent P (clipped (extend P X quiet N) s) := by
  apply Prune.weaken (r := (clipped (extend P X quiet N) s).cause)
    (consistent d) (fun _ _ edge => edge.1)
  · intro i j k ij jk
    exact ⟨trans d ij.1 jk.1,fun t live => ij.2 t (jk.2 t live)⟩
  intro i j hit
  have oldEdge := Prune.forced d.ok (x:=i) (y:=j) (hit.elim Prune.Path.po Prune.Path.sync)
  exact ⟨old oldEdge,compatibleCause all oldEdge⟩

theorem retainRead (d : Data P X quiet N)
    (valid : ∀ k, Consistent (program P (s k)) (execution X (s k)))
    (q : quiet b) (rd : P.access b=.read) :
    (clipped (extend P X quiet N) s).cause (X.readsFrom b) b :=
  ⟨added (commLocal d q (.readsFrom rd)),fun k live =>
    (exactRestriction d.ok).mp (valid k) b live rd⟩

/-- There is one greatest subrelation of the enhanced order that
    respects all original masks. All original causes and quiet RF edges
    survive. Nothing here assigns ticket coherence to an arbitrary Z. -/
theorem keepSchedule (d : Data P X quiet N) (all : ∀ k, Past X (s k))
    (valid : ∀ k, Consistent (program P (s k)) (execution X (s k))) :
    let T := clipped (extend P X quiet N) s
    Consistent P T ∧ T.readsFrom=X.readsFrom ∧ T.readValue=X.readValue ∧
    T.coherence=X.coherence ∧ (∀ a b, X.cause a b → T.cause a b) ∧
    (∀ b, quiet b → P.access b=.read → T.cause (X.readsFrom b) b) ∧
    (∀ a b, T.cause a b ↔ (extend P X quiet N).cause a b ∧ compatible s a b) ∧
    (∀ Z : Execution E V, (∀ k, Past Z (s k)) →
       ((∀ a b, Z.cause a b → T.cause a b) ↔ ∀ a b, Z.cause a b → (extend P X quiet N).cause a b)) ∧
    (∀ k, Past T (s k) ∧ Consistent (program P (s k)) (execution T (s k))) := by
  have ok := canKeep d all
  exact ⟨ok,rfl,rfl,rfl,fun _ _ hit => ⟨old hit,compatibleCause all hit⟩,
    fun _ => retainRead d valid,fun _ _ => Iff.rfl,fun _ => largest,fun k =>
      ⟨clippedPast _ _ k,(exactRestriction ok).mpr ((exactRestriction d.ok).mp (valid k))⟩⟩

#assert_proof_axioms compatibleCause
#assert_proof_axioms clippedPast
#assert_proof_axioms largest
#assert_proof_axioms canKeep
#assert_proof_axioms retainRead
#assert_proof_axioms keepSchedule
#print axioms keepSchedule
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
