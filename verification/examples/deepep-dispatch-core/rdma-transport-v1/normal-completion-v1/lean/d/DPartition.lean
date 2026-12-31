import DTwoHosts
import DAssemble

/-! An existing boundary in the actual assembled execution. Every byte
component already precedes every receiver queue; appending observers
keeps that boundary intact. No event is reclassified by its read value. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.EventGraph CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

structure Boundary (g : Graph) where
  side : g.E → Nat
  bound : ∀ e, side e = 0 ∨ side e = 2
  rises : ∀ {i j}, g.x.cause i j → side i ≤ side j
  full : ∀ {i j}, side i < side j → g.x.cause i j

namespace Boundary
open DHost.Append (Node)
variable {g : Graph} (p : Boundary g)

def after : Node g.E → Nat
  | .keep x => p.side x
  | _ => 2

theorem small (e : g.E) : p.side e ≤ 2 := by
  rcases p.bound e with a|a <;> omega

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    {m : Direct.Map v d n g.E g.A}

noncomputable def append (inv : DHost.Inventory g.p g.x m) :
    Boundary (DHost.Append.graph g inv) where
  side := after p
  bound := by
    intro e
    cases e with
    | keep x => exact p.bound x
    | _ => exact .inr rfl
  rises := by
    intro i j r
    change DHost.Append.cause g.x i j at r
    cases i <;> cases j <;> simp only [after,DHost.Append.cause] at r ⊢
      <;> first | exact p.rises r | exact p.small _ | exact Nat.le_refl _ | contradiction
  full := by
    intro i j lt
    change DHost.Append.cause g.x i j
    cases i <;> cases j <;> simp only [after,DHost.Append.cause] at lt ⊢
      <;> first
        | exact p.full lt
        | trivial
        | exact False.elim (Nat.not_lt_of_le (p.small _) lt)
        | exact False.elim (Nat.lt_irrefl _ lt)

open Reference
def parts {q : D → Safe.Plan} (t : Parts q) : Boundary (Parts.graph t) where
  side x := 2 * level x.1
  bound := by
    rintro ⟨i,_⟩
    cases i <;> simp [level]
  rises := by
    rintro i j (h|h)
    · exact Nat.mul_le_mul_left 2 (Nat.le_of_lt h)
    · cases h; exact Nat.le_refl _
  full := by
    intro i j h
    exact .inl (by omega)

#assert_proof_axioms small
#assert_proof_axioms append
#assert_proof_axioms parts
#print axioms append
end Boundary
end Q1.Progress.Output.Dispatch
