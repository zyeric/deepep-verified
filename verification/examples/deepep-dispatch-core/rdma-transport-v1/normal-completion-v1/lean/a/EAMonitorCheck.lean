import EAMonitor

/-! Fail-stop interpretation. A rejected attempt is never erased from a
tape to obtain acceptance. A caller may test another choice on the same
pre-state. The raw observer in EAMonitor remains usable independently. -/
namespace Q1.Progress.Evening.Monitor
open CreditBridge CreditBridge.Lift Viability

variable {l : Launch} {v : Pair.Trace l}

def push (x : Option (Machine l)) (k : Choice) : Option (Machine l) :=
  match x with
  | none => none
  | some pre => if permit pre k then some (feed pre k) else none

def enforce (l : Launch) (p : List Choice) : Option (Machine l) :=
  p.foldl push (some (start l))

theorem push_iff (x : Option (Machine l)) (k : Choice) (y : Machine l) :
    push x k = some y ↔ ∃ z, x = some z ∧ permit z k = true ∧ y = feed z k := by
  cases x with
  | none => simp [push]
  | some x =>
    change (if permit x k then some (feed x k) else none) = some y ↔ _
    constructor
    · split
      · intro e
        exact ⟨x,rfl,by assumption,(Option.some.inj e).symm⟩
      · intro e
        contradiction
    · rintro ⟨z,e,yes,rfl⟩
      obtain rfl := Option.some.inj e
      exact ite_eq_left yes

/-- Exact output and acceptance, for every cold native trace realizing
the input list. No completion premise and no chosen suffix. -/
theorem enforce_iff (init : v.state 0 = Pair.initial l) (i : Nat) (y : Machine l) :
    enforce l (Native.tape v.offer i) = some y ↔ Reach v i ∧ y = bindAt v i := by
  induction i generalizing y with
  | zero =>
    change some (start l) = some y ↔ _
    rw [initial init,Option.some.injEq]
    exact ⟨fun h => ⟨fun _ lt => False.elim (Nat.not_lt_zero _ lt),h.symm⟩,fun h => h.2.symm⟩
  | succ i ih =>
    rw [Native.tape_succ,enforce,List.foldl_append]
    change push (enforce l (Native.tape v.offer i)) (v.offer i) = some y ↔ _
    rw [push_iff,snoc]
    constructor
    · rintro ⟨z,seen,allowed,rfl⟩
      obtain ⟨before,eq⟩ := (ih z).mp seen
      subst z
      exact ⟨⟨before,(permit_iff v i).mp allowed⟩,next v i⟩
    · rintro ⟨⟨before,last⟩,rfl⟩
      exact ⟨_,(ih _).mpr ⟨before,rfl⟩,(permit_iff v i).mpr last,(next v i).symm⟩

theorem accepted_iff (init : v.state 0 = Pair.initial l) (i : Nat) :
    (enforce l (Native.tape v.offer i)).isSome = true ↔ Reach v i := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨y,yes⟩
    exact ((enforce_iff init i y).mp yes).1
  exact fun h => ⟨_,(enforce_iff init i _).mpr ⟨h,rfl⟩⟩

/-- At an admitted prefix, the local test accepts precisely those choices
that can still be retained together in a single exact fair continuation. -/
theorem extend_iff (init : v.state 0 = Pair.initial l) {i : Nat} {x : Machine l}
    (ok : enforce l (Native.tape v.offer i) = some x) :
    permit x (v.offer i) = true ↔
      ∃ w, JointSuccess .history v w (fun _ _ => true) (i+1) := by
  obtain ⟨before,eq⟩ := (enforce_iff init i x).mp ok
  subst x
  rw [permit_iff,←joint_iff init,←reach_iff init,snoc]
  exact ⟨fun h => ⟨before,h⟩,fun h => h.2⟩

/-- At every supplied cut the admitted state determines all future
monitor outputs for identical raw choices, with no equality of old tapes. -/
theorem same_future {p q : List Choice} (h : enforce l p = enforce l q) (r : List Choice) :
    enforce l (p ++ r) = enforce l (q ++ r) := by
  unfold enforce at *
  rw [List.foldl_append,List.foldl_append,h]

theorem permanent {p : List Choice} (h : enforce l p = none) (r : List Choice) :
    enforce l (p ++ r) = none := by
  unfold enforce at *
  rw [List.foldl_append,h]
  induction r with
  | nil => rfl
  | cons k r ih => exact ih

#assert_proof_axioms push_iff
#assert_proof_axioms enforce_iff
#assert_proof_axioms accepted_iff
#assert_proof_axioms extend_iff
#assert_proof_axioms same_future
#assert_proof_axioms permanent
end Q1.Progress.Evening.Monitor
