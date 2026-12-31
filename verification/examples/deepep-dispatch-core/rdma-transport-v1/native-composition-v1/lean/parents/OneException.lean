import ReportFailure
import LocalContract

/-! Name the unique missing scanner obligation in each counterexample.
The two runs have identical instruction, transport and copy guarantees.
Both even provide a bounded joint reread of the same address vector. -/
namespace Q1.Progress.Extra
open Checkpoint

variable {a : Input} {u : Run a} {d : D}

def VoteAt (u : Run a) (d : D) (r : R) :=
  Response u (.scan d) (atBoard u d (Vote r)) (rowResult u d r)
def ReportAt (u : Run a) (d : D) (r : R) (s : S) :=
  Response u (.scan d) (atBoard u d (Report r s)) (observed u d r s)

theorem cleanDomain (all : ∀ i, u.site i = .scan d → ExactAt u i) :
    (∀ r, VoteAt u d r) ∧ ∀ r s, ReportAt u d r s := by
  constructor
  · intro r visits
    exact visits.weaken fun i e => ⟨e,fun l => congrFun (congrFun (all i e.1) _) l⟩
  · intro r s visits
    apply visits.weaken
    intro i e
    have now := all i e.1
    refine ⟨e,?_⟩
    unfold observed
    unfold ExactAt at now
    rw [now]; exact Nat.min_le_right _ _

structure Shared (u : Run a) : Prop where
  init : u.state 0 = World.initial a
  workers : u.Workers
  transport : u.FairKind .transport
  copies : u.FairKind .copy
  joint : JointRetry u 18
  scalar : Ordinary u
  stuck : Cases.neverDone u

namespace Rows

theorem sole (a : Input) :
    Shared (trace a) ∧
    (∀ d r s, ReportAt (trace a) d r s) ∧
    (∀ d r, VoteAt (trace a) d r ↔ ¬ (d = 0 ∧ r = 1)) := by
  have clean (e : D) (ne : e ≠ 0) := cleanDomain (d := e) (u := trace a) (fun i site =>
    elsewhere a i (by rw [site]; simp [ne]))
  obtain ⟨init,workers,transport,copies,joint,_,fail⟩ := obstruction a
  refine ⟨⟨init,workers,transport,copies,joint,joint.ordinary,fail⟩,?_,?_⟩
  · intro e r s
    by_cases same : e = 0
    · subst e; exact columns a s r
    · exact (clean _ same).2 r s
  · intro e r
    constructor
    · rintro read ⟨rfl,rfl⟩
      exact failure a read
    · intro other
      by_cases same : e = 0
      · subst e
        by_cases zero : r = 0
        · subst r; exact rowZero a
        have n0 : r.val ≠ 0 := fun h => zero (Fin.ext h)
        have n1 : r.val ≠ 1 := fun h => other ⟨rfl,Fin.ext h⟩
        exact laterRows a r (by omega)
      · exact (clean _ same).1 r

end Rows
namespace Reports

theorem sole (large : 4 < a.total 0 0) :
    Shared (trace a) ∧ (∀ d r, VoteAt (trace a) d r) ∧
    (∀ d r s, ReportAt (trace a) d r s ↔ ¬ (d = 0 ∧ r = 1 ∧ s = 0)) := by
  have rest (e : D) (ne : e ≠ 0) := cleanDomain (d := e) (u := trace a) (fun i site =>
    elsewhere large i (by rw [site]; simp [ne]))
  obtain ⟨init,workers,transport,copies,joint,allFlags,fail,_⟩ := obstruction large
  refine ⟨⟨init,workers,transport,copies,joint,joint.ordinary,fail⟩,?_,?_⟩
  · intro e r
    by_cases same : e = 0
    · subst e; exact allFlags r
    · exact (rest _ same).1 r
  · intro e r s
    constructor
    · rintro read ⟨rfl,rfl,rfl⟩
      exact failure large read
    · intro other
      by_cases same : e = 0
      · subst e
        rcases two s with rfl|one
        · by_cases zero : r = 0
          · subst r; exact rowZero large
          have n0 : r.val ≠ 0 := fun h => zero (Fin.ext h)
          have n1 : r.val ≠ 1 := fun h => other ⟨rfl,Fin.ext h,rfl⟩
          exact clean large r 0 (.inl (by omega))
        · exact clean large r s (.inr one)
      · exact (rest _ same).2 r s

end Reports

theorem split (c : D) :
    let b := Routed.recorded.slice c
    (Shared (Rows.trace b) ∧ ¬ VoteAt (Rows.trace b) 0 1 ∧ ∀ d r s, ReportAt (Rows.trace b) d r s) ∧
    (Shared (Reports.trace b) ∧ ¬ ReportAt (Reports.trace b) 0 1 0 ∧
      ∀ d r, VoteAt (Reports.trace b) d r) := by
  obtain ⟨h,all,only⟩ := Rows.sole (Routed.recorded.slice c)
  obtain ⟨f,flags,col⟩ := Reports.sole (Routed.demands c 0 0).2
  exact ⟨⟨h,fun yes => (only 0 1).mp yes ⟨rfl,rfl⟩,all⟩,
    ⟨f,fun yes => (col 0 1 0).mp yes ⟨rfl,rfl,rfl⟩,flags⟩⟩

#assert_proof_axioms Rows.sole
#assert_proof_axioms Reports.sole
#assert_proof_axioms split
end Q1.Progress.Extra
