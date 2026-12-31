import DPartition
import DOrder
import DProduct

/-! Insert the cell provider between the existing ingress and receiver
tiers. Each old component keeps exactly its internal cause relation, not
merely inclusion. The new order is a model witness only. -/
namespace Q1.Progress.Output.Dispatch.Boundary
open CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
variable {g : Graph} (b : Boundary g) (a : Graph)

def level : (Collate.graph g a).E → Nat
  | ⟨false,e⟩ => b.side e
  | ⟨true,_⟩ => 1

theorem sameTag {i} {x y : (Collate.pair g a i).E}
    (lt : b.level a ⟨i,x⟩ < b.level a ⟨i,y⟩) :
    (Collate.graph g a).x.cause ⟨i,x⟩ ⟨i,y⟩ := by
  cases i
  · exact .inr (.both (b.full lt))
  · exact (Nat.lt_irrefl 1 lt).elim

def order : Order (Collate.graph g a) where
  level := b.level a
  rises := by
    rintro i j (lt|same)
    · exact False.elim (Nat.lt_irrefl 0 lt)
    · cases same with
      | @both k x y h =>
        cases k
        · exact b.rises h
        · exact Nat.le_refl _
  localize := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq lt
    have same : i = j := congrArg Sigma.fst eq
    subst j
    exact b.sameTag a lt

abbrev woven : Graph := (b.order a).graph

theorem internal {i} {x y : (Collate.pair g a i).E} :
    (b.woven a).x.cause ⟨i,x⟩ ⟨i,y⟩ ↔ (Collate.pair g a i).x.cause x y :=
  ⟨fun edge => (Union.cause (Collate.pair g a) Collate.tier).mp
    (edge.elim id (b.sameTag a)),fun h => .inl (.inr (.both h))⟩

def includeDevice : DHost.Inclusion g (b.woven a) where
  keep := Collate.device g a
  image m := (b.order a).lift ((Collate.embed g a).image m)
  event _ _ := rfl
  source _ := rfl
  value _ := rfl
  co := (Collate.embed g a).co
  cause i j := b.internal a (i := false) (x := i) (y := j)

theorem edges (i j : g.E) (k : a.E) (early : b.side i = 0) (late : b.side j = 2) :
    (b.woven a).x.cause (Collate.device g a i) (Collate.cells g a k) ∧
    (b.woven a).x.cause (Collate.cells g a k) (Collate.device g a j) := by
  have left : b.side i < 1 := by omega
  have right : 1 < b.side j := by omega
  exact ⟨.inr left,.inr right⟩

#assert_proof_axioms sameTag
#assert_proof_axioms internal
#assert_proof_axioms includeDevice
#assert_proof_axioms edges
#print axioms internal
end Q1.Progress.Output.Dispatch.Boundary
