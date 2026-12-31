import AMMaximal

/-! The bounds are attained independently. For a completed issue the
strict upper endpoint is the lesser of the fixed successor and last−1.
An unfinished issue with no following fixed point is genuinely unbounded. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open _root_.W2.Stream (Issue Posting Ended)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B}
variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) (p : Posting v)

def WindowAt (x : p.Written) (n : Nat) :=
  x.val.start ≤ n ∧ ∀ m, NextFixed u cold p x m → n ≤ m

def StrictAt (x : p.Written) (n : Nat) :=
  WindowAt u cold p x n ∧ ∀ e : Ended v, e.issue = x.val → n < e.last

theorem windowProduct (tick : Issue v → Nat) :
    MaxWindow u cold p tick ↔ ∀ x : p.Written, WindowAt u cold p x (tick x.val) :=
  ⟨fun h x => ⟨h.lower x,h.upper x⟩,fun h => ⟨fun x => (h x).1,fun x => (h x).2⟩⟩

theorem strictProduct (tick : Issue v → Nat) :
    MaxStrict u cold p tick ↔ ∀ x : p.Written, StrictAt u cold p x (tick x.val) := by
  constructor
  · rintro ⟨safe,strict⟩ x
    refine ⟨(windowProduct u cold p tick).mp safe x,?_⟩
    intro e eq
    rw [← eq]
    exact strict.prior e
  intro h
  have safe := (windowProduct u cold p tick).mpr (fun x => (h x).1)
  exact ⟨safe,⟨(maxRead u cold p safe).lower,fun e => (h (p.done e)).2 e rfl⟩⟩

theorem windowSingle (x : p.Written) (n : Nat) (ok : WindowAt u cold p x n) :
    MaxWindow u cold p (singleTick x.val n) := by
  apply (windowProduct u cold p _).mpr
  intro y
  by_cases eq : y = x
  · subst y
    rw [singleHere]
    exact ok
  have ne : y.val ≠ x.val := fun same => eq (Subtype.ext same)
  rw [singleAway _ _ _ ne]
  exact ⟨Nat.le_refl _,fun _ nextAt => Nat.le_of_lt nextAt.1⟩

theorem strictSingle (x : p.Written) (n : Nat) (ok : StrictAt u cold p x n) :
    MaxStrict u cold p (singleTick x.val n) :=
  ⟨windowSingle u cold p x n ok.1,(singleDelay_iff p x n).mpr ⟨ok.1.1,ok.2⟩⟩

theorem windowRange (x : p.Written) (n : Nat) :
    (∃ tick, MaxWindow u cold p tick ∧ tick x.val = n) ↔ WindowAt u cold p x n := by
  constructor
  · rintro ⟨tick,ok,rfl⟩
    exact (windowProduct u cold p tick).mp ok x
  exact fun ok => ⟨_,windowSingle u cold p x n ok,singleHere _ _⟩

theorem strictRange (x : p.Written) (n : Nat) :
    (∃ tick, MaxStrict u cold p tick ∧ tick x.val = n) ↔ StrictAt u cold p x n := by
  constructor
  · rintro ⟨tick,ok,rfl⟩
    exact (strictProduct u cold p tick).mp ok x
  exact fun ok => ⟨_,strictSingle u cold p x n ok,singleHere _ _⟩

theorem windowFinite (x : p.Written) {m : Nat}
    (first : NextFixed u cold p x m) (n : Nat) :
    (∃ tick, MaxWindow u cold p tick ∧ tick x.val = n) ↔ x.val.start ≤ n ∧ n ≤ m := by
  rw [windowRange]
  constructor
  · exact fun ok => ⟨ok.1,ok.2 m first⟩
  rintro ⟨lo,hi⟩
  exact ⟨lo,fun k there => Nat.le_trans hi (first.2.2 k there.1 there.2.1)⟩

theorem strictCompleted (e : Ended v) {m : Nat}
    (first : NextFixed u cold p (p.done e) m) (n : Nat) :
    (∃ tick, MaxStrict u cold p tick ∧ tick e.issue = n) ↔
      e.issue.start ≤ n ∧ n ≤ min m (e.last-1) := by
  have room := e.after
  apply (strictRange u cold p (p.done e) n).trans
  constructor
  · rintro ⟨⟨lo,hi⟩,prior⟩
    have lt := prior e rfl
    exact ⟨lo,Nat.le_min.mpr ⟨hi _ first,by omega⟩⟩
  rintro ⟨lo,hi⟩
  obtain ⟨limit,before⟩ := Nat.le_min.mp hi
  refine ⟨⟨lo,fun k there => Nat.le_trans limit (first.2.2 k there.1 there.2.1)⟩,?_⟩
  intro f key
  have same := f.key e key
  rw [same]
  omega

theorem strictOpen (x : p.Written) (none : ∀ e : Ended v, e.issue ≠ x.val) (n : Nat) :
    (∃ tick, MaxStrict u cold p tick ∧ tick x.val = n) ↔ WindowAt u cold p x n := by
  rw [strictRange]
  exact ⟨And.left,fun allowed => ⟨allowed,fun e eq => (none e eq).elim⟩⟩

theorem unbounded_iff (x : p.Written) :
    (¬ ∃ m, NextFixed u cold p x m) ↔
      ∀ n, x.val.start ≤ n → ∃ tick, MaxStrict u cold p tick ∧ tick x.val = n := by
  constructor
  · intro missing n le
    have none : ∀ e : Ended v, e.issue ≠ x.val := by
      intro e eq
      have after := e.after
      rw [eq] at after
      obtain ⟨m,first,_⟩ := firstFixed u cold p x e.last after (fixedEnd u cold p e)
      exact missing ⟨m,first⟩
    exact (strictOpen u cold p x none n).mpr
      ⟨le,fun m first => (missing ⟨m,first⟩).elim⟩
  rintro all ⟨m,first⟩
  obtain ⟨tick,ok,hit⟩ := all (m+1) (Nat.le_of_lt (Nat.lt_succ_of_lt first.1))
  have hi := ok.1.upper x m first
  rw [hit] at hi
  exact Nat.not_succ_le_self _ hi

#assert_proof_axioms windowProduct
#assert_proof_axioms strictProduct
#assert_proof_axioms windowSingle
#assert_proof_axioms strictSingle
#assert_proof_axioms windowRange
#assert_proof_axioms strictRange
#assert_proof_axioms windowFinite
#assert_proof_axioms strictCompleted
#assert_proof_axioms strictOpen
#assert_proof_axioms unbounded_iff
#print axioms strictCompleted
#print axioms unbounded_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
