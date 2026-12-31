import DFinish
import DProjection

/-! Stability at two completed cuts of ONE trace. The comparator
does not identify unrelated traces with identical inverse tables. -/
namespace Q1.Progress.Output.Dispatch.CompletedCuts
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2300000
variable {B : Launch} {v : Pair.Trace B} {n m : Nat} {d : D} {r : R} {e : Item}
    {a : Direct.Bytes B d} {w : Clocks}

theorem actual (x : Done v n) (y : Done v m) (row : Actual v d r n e) : Actual v d r m e := by
  refine ⟨row.member,row.locate,row.action,?_⟩
  have equal : taken (v.channel e.point.channel) d r n = taken (v.channel e.point.channel) d r m :=
    ((x _).windows d r).2.1.trans ((y _).windows d r).2.1.symm
  exact Nat.lt_of_lt_of_eq row.consumed equal

theorem observed (x : Cut v n) (y : Cut v m) (row : Line v d r n e w) :
    Line v d r m e w := by
  obtain ⟨_,line'⟩ := line y.cold (actual x.done.complete y.done.complete row.observed)
  rw [row.unique line']
  exact line'

theorem stops (x : Cut v n) (y : Cut v m) (p : Provided v n a) (q : Provided v m a)
    (row : Line v d r n e w) :
    (p.plan.q e.point.channel r).stop e.point.index =
      (q.plan.q e.point.channel r).stop e.point.index := by
  have also := observed x y row
  exact (Provided.stops p _ _ _ _ row.ended row.path.finish).trans
    (Provided.stops q _ _ _ _ also.ended also.path.finish).symm

private theorem ext {x y : Option Item} (same : ∀ k, x = some k ↔ y = some k) : x = y := by
  cases x with
  | some k => exact ((same k).mp rfl).symm
  | none =>
    cases y with
    | none => rfl
    | some k => exact (same k).mpr rfl

theorem tables (x : Cut v n) (y : Cut v m) (d : D) (r : R) :
    let p := DLayout.snapshots v n d r
    let q := DLayout.snapshots v m d r
    recover v d r n = recover v d r m ∧
      Inverse.atRow p B d r = Inverse.atRow q B d r ∧
      Inverse.pull p B d r = Inverse.pull q B d r := by
  have same (e : Item) : Actual v d r n e ↔ Actual v d r m e :=
    ⟨actual x.done.complete y.done.complete,actual y.done.complete x.done.complete⟩
  have px : ∀ c, DLayout.snapshots v n d r c = Output.observe v c d r n := fun _ => rfl
  have py : ∀ c, DLayout.snapshots v m d r c = Output.observe v c d r m := fun _ => rfl
  refine ⟨?_,?_,?_⟩
  · funext t
    apply ext
    intro a
    rw [recover_iff x.cold,recover_iff y.cold,same]
  · funext k
    apply ext
    intro a
    rw [Inverse.atRow_iff x.cold px,Inverse.atRow_iff y.cold py,same]
  · funext s t
    apply ext
    intro a
    rw [Inverse.pull_iff x.cold px,Inverse.pull_iff y.cold py,same]

#assert_proof_axioms actual
#assert_proof_axioms observed
#assert_proof_axioms stops
#assert_proof_axioms tables
#print axioms stops
#print axioms tables
end Q1.Progress.Output.Dispatch.CompletedCuts
