import ECTail
import ECCombine

/-! A trailing store extends just one address fiber. No comparison
between program events on disjoint address spaces is inferred. -/
namespace EveningC.SerialCut
open CommVerify.EventGraph
variable {E A U V I : Type} {s : Schedule E A} {m : E → Access}

theorem Tail.inFibers {s : I → Schedule E A} {f : I → E → Access}
    (h : ∀ i, Tail (s i) (f i)) :
    Tail (fibers s) (fun z => f z.1 z.2) := by
  refine ⟨SerialCut.inFibers (fun i => (h i).old),fun z => (h z.1).reads z.2,
    fun z => (h z.1).writes z.2,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ w z alias
    change (i,(s i).addr x) = (j,(s j).addr y) at alias
    obtain ⟨rfl,eq⟩ := Prod.mk.inj alias
    exact congrArg (Prod.mk _) ((h _).same x y w z eq)
  rintro ⟨i,x⟩ ⟨j,y⟩ rd z alias
  change (j,(s j).addr y) = (i,(s i).addr x) at alias
  obtain ⟨rfl,eq⟩ := Prod.mk.inj alias
  exact twice ((h _).last x y rd z eq)

theorem Tail.addRight {t : Schedule U V} (h : Tail s m) (rt : Valid t) :
    Tail (combine s t) (Sum.elim m t.access) := by
  refine ⟨together h.old rt,?_,?_,?_,?_⟩
  · rintro (x | x)
    · exact h.reads x
    exact Iff.rfl
  · rintro (x | x)
    · exact h.writes x
    exact id
  · rintro (x|x) (y|y) w z eq
    · exact congrArg Sum.inl (h.same x y w z (Sum.inl.inj eq))
    · contradiction
    · contradiction
    · exact False.elim (w.2 w.1)
  rintro (x|x) (y|y) rd z eq
  · exact h.last x y rd z (Sum.inl.inj eq)
  · contradiction
  · contradiction
  exact False.elim (z.2 z.1)

#assert_proof_axioms Tail.inFibers
#assert_proof_axioms Tail.addRight
end EveningC.SerialCut
