import DSupplied
import ECExport

/-! One answer keyed by the original source and token. The same
consumption witness and time select A's grant, C's operands, the B
emitter and every host sample. A miss does not invent a row or read. -/
namespace Q1.Progress.Output.Dispatch.Entrance.Supplied
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3300000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    (q : Supplied u fit h done)

def Account (d : D) (r : R) (s : S) (token : Nat) : Prop :=
  let z := q.placed.view (rings u h done fit)
  let m := q.source.m d
  let X := q.source.g.x
  let P := q.source.g.p
  ∃ e, ∃ a : Actual v d r n e, e.key B = (s,token) ∧
    Inverse.query B d r s token = some (e.row B d r) ∧
    (∀ y, Actual v d r n y → y.key B = (s,token) → y = e) ∧
    let x : Direct.Row v d n := ⟨r,e,a⟩
    ∃ j w k, Through z q.observers m x j w k (q.source.write d x) (q.source.read d x) ∧
      (∀ i l p, Through z q.observers m x i l p (q.source.write d x) (q.source.read d x) →
        i = j ∧ l = w ∧ p = k) ∧
      (4 ≤ e.ticket → ∃ t, Funding.Grant v d n e w t ∧
        ∀ y, Funding.Grant v d n e w y → y = t) ∧
      (∀ y, EveningC.At x y → w = y) ∧
      (∀ op, EveningC.Passage (u.bytes d) P X m (q.source.w d) x op) ∧
      (∀ b, EveningC.Hidden (u.bytes d) P X m (q.source.w d) x b) ∧
      ∀ f, let host := DHost.sample (q.observers.host d) x f
           let store := m.writer x (.output f)
           Lookup.answer q.observers d r s token f =
             some (Q.spec ((u.bytes d).input r) s token f) ∧
           store = (z.port d).capture.ev j.1 r (.emit j.2 f) ∧
           X.readsFrom host = store ∧
           X.readsFrom host = X.readsFrom (m.read x (.output f)) ∧
           X.readValue host = (u.bytes d).value x f ∧
           EveningC.Read P X (m.read x (.output f)) store ((u.bytes d).value x f)

def Indexed : Prop :=
  ∀ d r s token,
      (wants B d r s token ↔ q.Account d r s token) ∧
      (∀ f, Lookup.answer q.observers d r s token f = none ↔ ¬ wants B d r s token)

theorem byKey (d : D) (r : R) (s : S) (token : Nat) :
    (wants B d r s token ↔ q.Account d r s token) ∧
    (∀ f, Lookup.answer q.observers d r s token f = none ↔ ¬ wants B d r s token) := by
  obtain ⟨result,lookup,_,_⟩ := q.checked
  refine ⟨?_,lookup.absent d r s token⟩
  constructor
  · intro yes
    obtain ⟨e,a,key,query,one,j,w,k,path,exactly,fields⟩ :=
      (lookup.receipt d r s token).mp yes
    let x : Direct.Row v d n := ⟨r,e,a⟩
    obtain ⟨time,ops,hidden,read⟩ := (q.source.provider d).atLine path.batch.line
    refine ⟨e,a,key,query,one,j,w,k,path,exactly,
      Funding.grant (atCut h.cold done) h path.batch.line,time,ops,hidden,?_⟩
    intro f
    obtain ⟨_,seen,_,rf⟩ := result.same d x f
    exact ⟨fields f,seen.source.symm.trans (path.fromPrivate f).1,
      seen.source,rf,seen.value,read f⟩
  · rintro ⟨e,a,key,_⟩
    have yes := a.eligible
    rw [key] at yes
    exact yes

#assert_proof_axioms byKey
#print axioms byKey
end Q1.Progress.Output.Dispatch.Entrance.Supplied
