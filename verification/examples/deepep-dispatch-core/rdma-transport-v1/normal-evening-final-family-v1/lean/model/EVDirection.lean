import EVDetermine
import AMOrder

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

section
variable {E A : Type} {P : Program E A Nat} {X Z : Execution E Nat}
    {seen : E → Prop} {a b : E}

structure Regular (P : Program E A Nat) (X : Execution E Nat)
    (seen : E → Prop) : Prop where
  ok : Consistent P X
  writes : ∀ i j, seen j → X.coherence i j → X.cause i j
  reads : ∀ i j, seen i → seen j → Communication P X i j → X.cause i j
  address : ∀ i j, P.address i = P.address j → (seen i ↔ seen j)

theorem readerOrder (good : Regular P X seen)
    (rd : P.access a = .read) (wr : P.access b = .write)
    (addr : P.address a = P.address b) (yes : seen a) :
    X.cause a b ∨ X.cause b a := by
  have src := (good.address _ _ (good.ok.rfSameAddress rd)).mpr yes
  have before := good.reads _ _ src yes (.readsFrom rd)
  by_cases eq : b = X.readsFrom a
  · rw [eq]
    exact .inr before
  rcases good.ok.coherenceTotal wr (good.ok.rfIsWrite rd)
    (addr.symm.trans (good.ok.rfSameAddress rd).symm) eq with old|next
  · exact .inr (good.ok.causeTrans (good.writes b _ src old) before)
  exact .inl (good.reads _ _ yes ((good.address _ _ addr).mp yes) (.fromRead rd next))

theorem orderedConflict (good : Regular P X seen) (edge : conflict P a b)
    (yes : seen b) (ne : a ≠ b) : X.cause a b ∨ X.cause b a := by
  have left := (good.address _ _ edge.1).mpr yes
  rcases edge with ⟨loc,(⟨wa,rb|wb⟩|⟨ra,wb⟩)⟩
  · exact (readerOrder good rb wa loc.symm yes).symm
  · exact (good.ok.coherenceTotal wa wb loc ne).imp
      (good.writes _ _ yes) (good.writes _ _ left)
  exact readerOrder good ra wb loc left

theorem reflectConflict (good : Regular P X seen) (ok : Consistent P Z)
    (cover : ∀ i j, X.cause i j → Z.cause i j) (edge : conflict P a b)
    (yes : seen b) : Z.cause a b ↔ X.cause a b := by
  refine ⟨?_,cover _ _⟩
  intro hit
  have ne : a ≠ b := by rintro rfl;exact ok.causeIrrefl _ hit
  exact (orderedConflict good edge yes ne).resolve_right
    (fun back => ok.causeIrrefl _ (ok.causeTrans hit (cover _ _ back)))

end

#assert_proof_axioms readerOrder
#assert_proof_axioms orderedConflict
#assert_proof_axioms reflectConflict
#print axioms reflectConflict
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
