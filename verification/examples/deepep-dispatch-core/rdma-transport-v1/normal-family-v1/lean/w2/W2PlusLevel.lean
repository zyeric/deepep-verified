import W2PlusMerge

/-! A ceiling for the additional bracket constraints. The ceiling is
used only to prove absence of cycles and same-location interference.
Its complete cross-tier order is not part of the proposed model. -/
namespace Q1.Progress.Output.Dispatch.W2.Full
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO W2PO.Sparse
open Reference (Parts Component)
open DHost.Append (Node)
set_option maxRecDepth 32768
set_option maxHeartbeats 3900000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {d : D} {m : Direct.Map v d n g.E g.A}

def ceilings {p : D → Safe.Plan} {t : Parts p} (norm : Parts.Normalized t) :
    Order (sparse norm).graph where
  level x := Reference.level x.1 * 2
  rises := by
    intro i j cause
    rcases (sparse norm).upper cause with edge|lt
    · rw [oldTag (t := t) edge]
      exact Nat.le_refl _
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt lt)
  localize := by
    intro i j loc lt
    have eq : i.1 = j.1 := congrArg (fun x : Union.A (Parts.family t) => x.1) loc
    rw [eq] at lt
    exact False.elim (Nat.lt_irrefl _ lt)

def nextLevel (p : Order g) : Node g.E → Nat
  | .keep x => min (p.level x) 2
  | _ => 2

private theorem capMono {i j : Nat} (le : i ≤ j) : min i 2 ≤ min j 2 := by omega

def extend (p : Order g) (inv : DHost.Inventory g.p g.x m) :
    Order (DHost.Append.graph g inv) where
  level := nextLevel p
  rises := by
    intro i j edge
    cases i <;> cases j <;> first
      | exact Nat.le_refl _
      | exact Nat.min_le_right _ _
      | exact False.elim edge
      | exact capMono (p.rises edge)
  localize := by
    intro i j loc lt
    cases i <;> cases j <;> first
      | exact False.elim (Nat.lt_irrefl 2 lt)
      | exact True.intro
      | exact False.elim (Nat.not_lt_of_ge (Nat.min_le_right _ _) lt)
      | exact p.localize (Option.some.inj loc)
          (Nat.lt_of_not_ge (fun le => Nat.not_lt_of_ge (capMono le) lt))

def combineLevel (a : Graph) (p : Order g) : (Collate.graph g a).E → Nat
  | ⟨false,i⟩ => p.level i
  | ⟨true,_⟩ => 1

def combineOrder (a : Graph) (p : Order g) : Order (Collate.graph g a) where
  level := combineLevel a p
  rises := by
    rintro i j (lt|same)
    · exact False.elim (Nat.lt_irrefl 0 lt)
    cases same with
    | @both b i j edge =>
      cases b
      · exact p.rises edge
      exact Nat.le_refl _
  localize := by
    rintro ⟨b,i⟩ ⟨c,j⟩ loc lt
    have id : b = c := congrArg (fun x : Union.A (Collate.pair g a) => x.1) loc
    subst c
    cases b
    · have eq : g.p.address i = g.p.address j := eq_of_heq (Sigma.mk.inj loc).2
      exact .inr (.both (p.localize eq lt))
    exact False.elim (Nat.lt_irrefl 1 lt)

def through {p : Order g} (r : Trim p) (z : Order g)
    (rises : ∀ i j, r.edge i j → z.level i ≤ z.level j) : Order r.graph where
  level := z.level
  rises := by
    intro i j path
    exact Hull.least (fun i j => z.level i ≤ z.level j) (fun _ _ e => z.rises e)
      rises (fun _ _ _ a b => Nat.le_trans a b) path
  localize eq lt := .keep (z.localize eq lt)

def unchanged (s : Schedule g) (p : Order g) : Order s.graph :=
  ⟨p.level,fun e => p.rises e,fun e l => p.localize e l⟩

#assert_proof_axioms ceilings
#assert_proof_axioms extend
#assert_proof_axioms combineOrder
#assert_proof_axioms through
#assert_proof_axioms unchanged
end Q1.Progress.Output.Dispatch.W2.Full
