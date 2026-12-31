import DLookup

/-! A single query interface. A hit fixes an actual Item, a receiver
event, all the original clocks and the first issuance of its observed
batch endpoint. This uniqueness concerns the publication of the value,
not which of several equal-value physical stores the hardware saw. -/
namespace Q1.Progress.Output.Dispatch.Lookup
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2700000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {o : Observers z}
    {m : ∀ d, Direct.Map v d n g.E g.A} {fill pull : CellsAt v n g}
    {d : D} {r : R} {s : S} {t : Nat}

def Receipt (z : DeviceView v n u g) (o : Observers z)
    (m : ∀ d, Direct.Map v d n g.E g.A) (fill pull : CellsAt v n g)
    (d : D) (r : R) (s : S) (t : Nat) :=
  ∃ e, ∃ a : Actual v d r n e, e.key B = (s,t) ∧
    Inverse.query B d r s t = some (e.row B d r) ∧
    (∀ y, Actual v d r n y → y.key B = (s,t) → y = e) ∧
    let x : Direct.Row v d n := ⟨r,e,a⟩
    ∃ j w k, Through z o (m d) x j w k (fill d x) (pull d x) ∧
      (∀ i l p, Through z o (m d) x i l p (fill d x) (pull d x) →
        i = j ∧ l = w ∧ p = k) ∧
      ∀ f, answer o d r s t f = some (Q.spec ((u.bytes d).input r) s t f)

structure Answers (z : DeviceView v n u g) (o : Observers z)
    (m : ∀ d, Direct.Map v d n g.E g.A) (fill pull : CellsAt v n g) : Prop where
  receipt : ∀ d r s t, wants B d r s t ↔ Receipt z o m fill pull d r s t
  read : ∀ d r s t f b, answer o d r s t f = some b ↔
    wants B d r s t ∧ b = Q.spec ((u.bytes d).input r) s t f
  absent : ∀ d r s t f, answer o d r s t f = none ↔ ¬ wants B d r s t

theorem answers (h : EndToEnd z o m fill pull) : Answers z o m fill pull := by
  refine ⟨?_,answer_iff h,miss o⟩
  intro d r s t
  constructor
  · intro yes
    obtain ⟨e,a,key,query,only,j,w,k,got,fields⟩ := byToken h yes
    refine ⟨e,a,key,query,only,j,w,k,got,?_,fields⟩
    intro i l p other
    obtain ⟨eq,eq'⟩ := got.row.once i l other.row.result
    subst i
    subst l
    exact ⟨rfl,rfl,got.unique p other.batch⟩
  · rintro ⟨e,a,key,_⟩
    have wanted := a.eligible
    rw [key] at wanted
    exact wanted

#assert_proof_axioms answers
#print axioms answers
end Q1.Progress.Output.Dispatch.Lookup
