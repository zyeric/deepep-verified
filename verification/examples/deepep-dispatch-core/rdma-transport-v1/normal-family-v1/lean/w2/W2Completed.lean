import W2Source
import W2Capture
import DCompareGiven

/-! A constant graph after completion, with whole-plan casts supporting
the dependent interfaces at each cut. This is a construction from any
single supplied graph and does not identify two arbitrary witnesses. -/
namespace Q1.Progress.Output.Dispatch.W2
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 3400000
variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
  {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
  {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
  (q : Supplied u fit h done)
  (p : Q1.Progress.Evening.Provider v k) (stop : v.Finished k)

local notation "c0" => atCut h.cold done
local notation "c1" => atCut p.cold stop
local notation "z0" => q.placed.view (rings u h done fit)
local notation "z1" => InPlace.view (place q.placed p stop) (rings u p stop fit)

theorem output (d : D) :
    Stack.output z1 d = mapped c0 c1 (Stack.output z0 d) :=
  moveMap c0 c1 (q.placed.received d) (W2Cut.planEq u fit h done p stop d) d

noncomputable def readers : Observers z1 where
  host := q.observers.host
  ordered := by
    intro d
    change DHost.Reader _ _ (Stack.output z1 d) _
    rw [output q p stop d]
    let a := q.observers.ordered d
    exact ⟨fun b f => ⟨(a.cell (old c0 c1 b) f).read,(a.cell (old c0 c1 b) f).address⟩,
      fun b => a.sync (old c0 c1 b)⟩
  distinct := by
    intro d b f
    change _ ≠ (Stack.output z1 d).read b (.output f)
    rw [output q p stop d]
    exact q.observers.distinct d (old c0 c1 b) f

noncomputable def reindex : Supplied u fit p stop where
  source := source c0 c1 q.source
  placed := place q.placed p stop
  observers := readers q p stop
  shares := by
    intro d b f
    change _ = (Stack.output z1 d).addr (Direct.cell b (.output f))
    rw [output q p stop d]
    exact q.shares d (old c0 c1 b) f

theorem preserve : (reindex q p stop).source.g = q.source.g := rfl

theorem identities (d : D) :
    let z := reindex q p stop
    z.source.m d = mapped c0 c1 (q.source.m d) ∧
    z.source.w d = geared c0 c1 (q.source.w d) ∧
    z.observers.host d = q.observers.host d ∧
    HEq (z.placed.received d) (q.placed.received d) := by
  have keep {a b : Safe.Plan} {g : Graph} (i : Capture g a) (eq : a = b) :
      HEq (move i eq) i := by cases eq; rfl
  exact ⟨rfl,rfl,rfl,keep (q.placed.received d) (W2Cut.planEq u fit h done p stop d)⟩

theorem reuse :
    (reindex q p stop).Checked ∧ q.Agree (reindex q p stop) ∧
    ∀ d, ∀ b : Direct.Row v d k, ∀ f,
      ((reindex q p stop).source.m d).writer b (.output f) =
        (Stack.output z0 d).writer (old c0 c1 b) (.output f) ∧
      q.source.g.x.readsFrom (DHost.sample (q.observers.host d) b f) =
        ((reindex q p stop).source.m d).writer b (.output f) := by
  refine ⟨Supplied.checked _,q.agree _,?_⟩
  intro d b f
  have v0 := q.checked.1.same d (old c0 c1 b) f
  exact ⟨v0.1,v0.2.1.source⟩

#assert_proof_axioms output
#assert_proof_axioms readers
#assert_proof_axioms reindex
#assert_proof_axioms preserve
#assert_proof_axioms identities
#assert_proof_axioms reuse
#print axioms reuse
end Q1.Progress.Output.Dispatch.W2
