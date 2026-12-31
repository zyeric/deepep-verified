import AHNecessary

/-! The exact projection cannot depend on how a finite history is
continued. Equality of the offers includes all lane samples. We do not
use equality of a final world in place of equality of histories. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

variable {v' : Run a}

def Same (u v : Run a) (n : Nat) :=
  u.state 0 = v.state 0 ∧ ∀ j, j < n → u.offer j = v.offer j

theorem Same.symm (h : Same u v' n) : Same v' u n :=
  ⟨h.1.symm,fun i hi => (h.2 i hi).symm⟩

theorem Same.restrict (h : Same u v' n) (le : i ≤ n) : Same u v' i :=
  ⟨h.1,fun j hj => h.2 j (Nat.lt_of_lt_of_le hj le)⟩

theorem Same.state (h : Same u v' n) (le : i ≤ n) : u.state i = v'.state i := by
  induction i with
  | zero => exact h.1
  | succ i ih =>
    rw [u.next,v'.next]
    unfold Run.site Run.values
    rw [ih (by omega),h.2 i le]

theorem Same.values (h : Same u v' n) (lt : i < n) : u.values i = v'.values i := by
  rw [Run.values,Run.values,h.2 i lt,h.state (Nat.le_of_lt lt)]

theorem Same.site (h : Same u v' n) (lt : i < n) : u.site i = v'.site i := by
  rw [Run.site,Run.site,h.2 i lt]

theorem Same.labels (h : Same u v' n) (lt : i < n) (d : D) (s : S) :
    expected u d s i = expected v' d s i := by
  simp only [expected,controls,board,txTags,h.state (i := i+1) lt,
    h.state (Nat.le_of_lt lt),h.values lt,h.site lt]

theorem Coupled.transfer (h : Coupled u c d n t fs) (agree : Same u v' n) :
    Coupled v' c d n t fs := by
  induction h with
  | initial init => exact .initial (agree.1.symm.trans init)
  | @more i p f y zs old path here exactAt ih =>
    apply Coupled.more (ih (agree.restrict (Nat.le_succ i))) path
    · rw [←agree.state (Nat.le_refl _)]; exact here
    exact fun s => (exactAt s).trans (agree.labels (Nat.lt_succ_self i) d s)

theorem Same.reads (agree : Same u v' n) (init : u.state 0 = World.initial a)
    (ok : Reads u d n) : Reads v' d n := by
  obtain ⟨_,_,path⟩ := exactPrefix _ init 0 d n ok
  exact (path.transfer agree).reads

def replaceAt (u : Run a) (n : Nat) (o : Attempt) : Run a :=
  driveRun u.origin (fun i => if i = n then o else u.offer i)

theorem sameBefore (u : Run a) (n : Nat) (o : Attempt) : Same u (replaceAt u n o) n := by
  refine ⟨rfl,?_⟩
  intro j lt
  change u.offer j = if j = n then o else u.offer j
  rw [ite_eq_right (Nat.ne_of_lt lt)]

theorem changedAt (u : Run a) (n : Nat) (o : Attempt) : (replaceAt u n o).offer n = o := by
  change (if n = n then o else u.offer n) = _
  rw [ite_eq_left rfl]

#assert_proof_axioms Coupled.transfer
#assert_proof_axioms Same.reads
end Q1.Progress.CreditBridge.Lift
