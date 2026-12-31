import O1Align

/-! The plan, the execution of its two channels, and the native trace are
fixed parameters. This theorem consumes an already supplied Joint.
It does not produce a physical execution, or justify that an observed
field read belongs to the graph. -/
namespace Q1.Progress.Output.Bridge
open CommVerify.DeepEP.Normal
variable {B : Launch} {v : Pair.Trace B} {d : D} {a : Safe.Plan}
  {r : R} {n : Nat} {e : Item}

structure Fields (B : Launch) (d : D) (e : Item) (a : Safe.Plan) (r : R)
    (z : Safe.Execution a) (j : a.Event r) : Prop where
  matched : Matches B d e a r j
  joint : Q.Correct ((a.packed j.1).input r) (a.pref j.1 r) ((z.run j.1).e r)
    (e.key B).1 (e.key B).2
  scatter : ∀ l, Q.scatter ((z.run j.1).e r) (a.pref j.1 r) j.2 l = e.row B d r
  load : ∀ u, ((z.run j.1).e r).readsFrom (.load j.2 u) = .put j.2 u.field
  tile : ∀ w, ((z.run j.1).e r).readsFrom (.pull j.2 w) = .fill j.2 w
  fetch : ∀ f, ((z.run j.1).e r).readsFrom (.fetch j.2 f) = .emit j.2 f ∧
    ((z.run j.1).e r).readValue (.fetch j.2 f) =
      Q.spec (a.input r) (e.key B).1 (e.key B).2 f

theorem fieldsOf (z : Safe.Execution a) {j : a.Event r}
    (matchJ : Matches B d e a r j) : Fields B d e a r z j := by
  have k := matchJ.2.2.2.1
  have row := matchJ.2.2.2.2
  have ok := (Safe.safety z).output j.1 r j.2
  refine ⟨matchJ,?_,fun l => (ok.1 l).trans row.symm,ok.2.1,ok.2.2.1,?_⟩
  · rw [k]
    exact ((z.run j.1).result r _ _).mp ((a.selects j.1 r _ _).mpr (a.origin j))
  · rw [k]
    exact ok.2.2.2

theorem exactFields (h : Aligned v n d a r) (z : Safe.Execution a) :
    (∀ e, Actual v d r n e → ∃ j, Fields B d e a r z j ∧
      ∀ k, Fields B d e a r z k → k = j) ∧
    (∀ j, ∃ e, Actual v d r n e ∧ Fields B d e a r z j ∧
      ∀ f, Actual v d r n f → Fields B d f a r z j → f = e) := by
  constructor
  · intro e actual
    obtain ⟨j,matchJ,uniq⟩ := h.forward actual
    exact ⟨j,fieldsOf z matchJ,fun k f => uniq k f.matched⟩
  · intro j
    obtain ⟨e,x,matchJ,uniq⟩ := h.backward j
    exact ⟨e,x,fieldsOf z matchJ,fun f y w => uniq f y w.matched⟩

theorem congruent {C : Launch} {u : Pair.Trace C} {m : Nat} {b : Safe.Plan} {f : Item}
    (x : Actual v d r n e) (y : Actual u d r m f)
    (left : Aligned v n d a r) (right : Aligned u m d b r)
    (z : Safe.Execution a) (w : Safe.Execution b)
    (same : Safe.Credit.SameRouting a b)
    (data : ∀ r s t g, a.wants r s t → Q.spec (a.input r) s t g = Q.spec (b.input r) s t g)
    (row : e.row B d r = f.row C d r) :
    e.key B = f.key C ∧ ∃ i j, Fields B d e a r z i ∧ Fields C d f b r w j ∧
      ∀ g, ((z.run i.1).e r).readValue (.fetch i.2 g) =
        ((w.run j.1).e r).readValue (.fetch j.2 g) := by
  obtain ⟨i,l,_⟩ := left.forward x
  obtain ⟨j,k,_⟩ := right.forward y
  have eq := l.2.2.2.2.symm.trans (row.trans k.2.2.2.2)
  exact ⟨l.2.2.2.1.trans ((same.key i j eq).trans k.2.2.2.1.symm),
    i,j,fieldsOf z l,fieldsOf w k,same.fetch data z w i j eq⟩

#assert_proof_axioms exactFields
#assert_proof_axioms congruent
end Q1.Progress.Output.Bridge
