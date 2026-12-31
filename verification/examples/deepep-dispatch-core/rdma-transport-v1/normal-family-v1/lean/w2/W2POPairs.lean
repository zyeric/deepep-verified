import W2POThin
import W2POBoundary

/-! Exact single-pair deletion test. In a one-way tagged union no
transitive path crosses the tag boundary twice. Deleting a direct pair
does not by itself imply deletion of its causal consequence. -/
namespace Q1.Progress.Output.Dispatch.W2PO
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Hull
variable {E : Type} {R A : E → E → Prop} {i j : E}

def Weak (R : E → E → Prop) (i j : E) := i = j ∨ R i j

def Via (R A : E → E → Prop) (i j : E) :=
  ∃ x y, Weak R i x ∧ A x y ∧ Weak R y j

theorem through (h : Via R A i j) : Hull R A i j := by
  obtain ⟨x,y,a,b,c⟩ := h
  have right : Hull R A x j := by
    rcases c with eq|lt
    · subst j
      exact .add b
    · exact .trans (.add b) (.keep lt)
  rcases a with eq|lt
  · subst i
    exact right
  · exact .trans (.keep lt) right

theorem one_way (tag : E → Bool)
    (step : ∀ i j k, R i j → R j k → R i k)
    (same : ∀ i j, R i j → tag i = tag j)
    (cross : ∀ i j, A i j → tag i = true ∧ tag j = false) :
    Hull R A i j ↔ R i j ∨ Via R A i j := by
  have flat : ∀ i j, Weak R i j → tag i = tag j :=
    fun _ _ e => e.elim (congrArg tag) (same _ _)
  constructor
  · intro path
    induction path with
    | keep h => exact Or.inl h
    | add h => exact Or.inr ⟨_,_,Or.inl rfl,h,Or.inl rfl⟩
    | trans _ _ left right =>
      rcases left with a|⟨x,y,u,h,v⟩
      · rcases right with b|⟨x,y,u,h,v⟩
        · exact .inl (step _ _ _ a b)
        refine .inr ⟨x,y,?_,h,v⟩
        rcases u with eq|lt
        · subst x
          exact .inr a
        · exact .inr (step _ _ _ a lt)
      · rcases right with b|⟨i,j,s,k,t⟩
        · refine .inr ⟨x,y,u,h,?_⟩
          rcases v with eq|lt
          · subst y
            exact .inr b
          · exact .inr (step _ _ _ lt b)
        · have eq := (flat _ _ v).trans (flat _ _ s)
          exact False.elim (Bool.false_ne_true
            ((cross _ _ h).2.symm.trans (eq.trans (cross _ _ k).1)))
  · exact fun h => h.elim Hull.keep through
end Hull

namespace Trim
variable {g : Graph} {p : Order g} (r : Trim p)

/-- Drop an event pair, including every duplicate label for that pair. -/
def omitPair (i j : g.E) : Trim p where
  edge x y := r.edge x y ∧ ¬ (x = i ∧ y = j)
  bounded h := r.bounded h.1

def Forced (i j : g.E) :=
  ∀ Y : Execution g.E Nat, Consistent r.stamp.program Y →
    (∀ x y, g.x.cause x y → Y.cause x y) → Y.cause i j

theorem forced_iff (i j : g.E) : r.Forced i j ↔ r.x.cause i j :=
  ⟨fun h => h r.x r.stamp.consistent (fun _ _ e => Hull.keep e),
    fun h y ok keep => r.least y ok keep h⟩

/-- The alternative has exactly the old values, RF and coherence. -/
theorem witness (i j : g.E) (h : ¬ r.Forced i j) :
    Consistent r.stamp.program r.x ∧ ¬ r.x.cause i j ∧
    r.x.readsFrom = g.x.readsFrom ∧ r.x.readValue = g.x.readValue ∧
    r.x.coherence = g.x.coherence ∧ (∀ x y, g.x.cause x y → r.x.cause x y) :=
  ⟨r.stamp.consistent,fun e => h ((r.forced_iff i j).mpr e),rfl,rfl,rfl,
    fun _ _ e => Hull.keep e⟩

theorem delete_iff (tag : g.E → Bool) (same : ∀ i j, g.x.cause i j → tag i = tag j)
    (cross : ∀ i j, r.edge i j → tag i = true ∧ tag j = false)
    {i j} (used : r.edge i j) :
    (r.omitPair i j).Forced i j ↔ Hull.Via g.x.cause (r.omitPair i j).edge i j := by
  rw [(r.omitPair i j).forced_iff]
  have test := Hull.one_way (R := g.x.cause) (A := (r.omitPair i j).edge) (i := i) (j := j)
    tag (fun _ _ _ a b => g.ok.causeTrans a b) same (fun _ _ h => cross _ _ h.1)
  refine test.trans ⟨?_,Or.inr⟩
  rintro (e|path)
  · exact False.elim (Bool.false_ne_true ((cross _ _ used).2.symm.trans
      ((same _ _ e).symm.trans (cross _ _ used).1)))
  · exact path
end Trim

namespace Thin
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g a : Graph} (p : Boundary g) (z : DeviceView v n u g)
    (m : ∀ d, Direct.Map v d n a.E a.A)
    (pre : Overlay.Before (p.inserted a z) (Collate.maps g a m))

theorem sides {i j} (h : (bridge (p.order a) pre).edge i j) :
    i.1 = true ∧ j.1 = false := by
  obtain ⟨d,x,t,f,_,rfl,rfl⟩ := h
  rw [p.output a z d]
  exact ⟨rfl,rfl⟩

theorem beforeTag (g a : Graph) (i j : (Collate.graph g a).E)
    (h : (Collate.graph g a).x.cause i j) : i.1 = j.1 := by
  rcases h with lt|same
  · exact False.elim (Nat.lt_irrefl 0 lt)
  · exact same_tag (Collate.pair g a) same

theorem deletion {i j} (used : (bridge (p.order a) pre).edge i j) :
    let r := (bridge (p.order a) pre).omitPair i j
    r.Forced i j ↔ Hull.Via (Collate.graph g a).x.cause r.edge i j :=
  (bridge (p.order a) pre).delete_iff Sigma.fst (beforeTag g a)
    (fun _ _ h => sides p z m pre h) used

theorem no_return (i : g.E) (j : a.E) :
    ¬ (bridge (p.order a) pre).x.cause (Collate.device g a i) (Collate.cells g a j) := by
  intro h
  have route := Hull.least (old := (Collate.graph g a).x.cause)
    (edge := (bridge (p.order a) pre).edge)
    (fun x y => x.1 = false → y.1 = false)
    (fun x y e eq => (beforeTag g a x y e).symm.trans eq)
    (fun _ _ e _ => (sides p z m pre e).2)
    (fun _ _ _ l t eq => t (l eq)) h
  exact Bool.false_ne_true (route rfl).symm
end Thin

#assert_proof_axioms Hull.through
#assert_proof_axioms Hull.one_way
#assert_proof_axioms Trim.omitPair
#assert_proof_axioms Trim.forced_iff
#assert_proof_axioms Trim.witness
#assert_proof_axioms Trim.delete_iff
#assert_proof_axioms Thin.sides
#assert_proof_axioms Thin.beforeTag
#assert_proof_axioms Thin.deletion
#assert_proof_axioms Thin.no_return
#print axioms Thin.deletion
#print axioms Thin.no_return
end Q1.Progress.Output.Dispatch.W2PO
