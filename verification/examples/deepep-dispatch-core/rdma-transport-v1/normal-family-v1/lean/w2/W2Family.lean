import W2Mask

/-! Exact finite-prefix criterion for a fixed execution and a partial
observation calendar. Use actual readsFrom for retained reads. Cause
need not order RF. Unlabelled events need not become live before the
observed end of the calendar. -/
namespace W2.Mask
open CommVerify.EventGraph
variable {E A V : Type} {P : Program E A V} {X : Execution E V} {mark : E → Nat → Prop}
    {i j k : E} {m n : Nat}

/-- Both closure obligations. This is a predecessor relation, not a new
happens-before relation. Even RF cycles are not rejected by definition. -/
inductive Cone (P : Program E A V) (X : Execution E V) : E → E → Prop
  | refl (e) : Cone P X e e
  | cause {e z q} : X.cause e z → Cone P X z q → Cone P X e q
  | source {r q} : P.access r = .read → Cone P X r q → Cone P X (X.readsFrom r) q

def Window (P : Program E A V) (X : Execution E V) (mark : E → Nat → Prop)
    (n : Nat) (i : E) : Prop :=
  ∃ j t, Cone P X i j ∧ mark j t ∧ t < n

def Ordered (P : Program E A V) (X : Execution E V) (mark : E → Nat → Prop) : Prop :=
  ∀ i j a b, mark i a → mark j b → Cone P X i j → a ≤ b

structure Family (P : Program E A V) (X : Execution E V) (mark : E → Nat → Prop)
    (seen : Nat → E → Prop) : Prop where
  exactAt : ∀ i t, mark i t → ∀ n, seen n i ↔ t < n
  grows : ∀ m n, m ≤ n → ∀ i, seen m i → seen n i
  past : ∀ n, Past X (seen n)
  check : ∀ n, Consistent (program P (seen n)) (execution X (seen n))

theorem backward {s : E → Prop} (back : Backed P X s) (past : Past X s)
    (path : Cone P X i j) (hit : s j) : s i := by
  induction path with
  | refl => exact hit
  | cause edge _ ih => exact past _ _ edge (ih hit)
  | source read _ ih => exact back _ (ih hit) read

theorem backedWindow (P : Program E A V) (X : Execution E V) (mark : E → Nat → Prop) (n) :
    Backed P X (Window P X mark n) := by
  rintro r ⟨e,t,h,a,lt⟩ read
  exact ⟨e,t,.source read h,a,lt⟩

theorem pastWindow (P : Program E A V) (X : Execution E V) (mark : E → Nat → Prop) (n) :
    Past X (Window P X mark n) := by
  rintro i j edge ⟨e,t,h,a,lt⟩
  exact ⟨e,t,.cause edge h,a,lt⟩

theorem build (ok : Consistent P X) (h : Ordered P X mark) :
    Family P X mark (Window P X mark) where
  exactAt i a ma n := by
    constructor
    · rintro ⟨j,b,path,mb,lt⟩
      exact Nat.lt_of_le_of_lt (h i j a b ma mb path) lt
    exact fun lt => ⟨i,a,.refl i,ma,lt⟩
  grows := by
    rintro m n le i ⟨j,b,path,mb,lt⟩
    exact ⟨j,b,path,mb,Nat.lt_of_lt_of_le lt le⟩
  past := pastWindow _ _ _
  check n := (exactRestriction ok).mpr (backedWindow _ _ _ n)

variable {seen : Nat → E → Prop}
theorem Family.least (q : Family P X mark seen) (ok : Consistent P X)
    (hit : Window P X mark n i) : seen n i := by
  obtain ⟨j,t,path,when,lt⟩ := hit
  exact backward ((exactRestriction ok).mp (q.check n)) (q.past n) path
    ((q.exactAt j t when n).mpr lt)

theorem criterion (ok : Consistent P X) :
    (∃ seen, Family P X mark seen) ↔ Ordered P X mark := by
  constructor
  · rintro ⟨seen,q⟩ i j a b ma mb path
    exact Nat.le_of_lt_succ ((q.exactAt i a ma (b+1)).mp
      (q.least ok ⟨j,b,path,mb,Nat.lt_succ_self b⟩))
  exact fun h => ⟨_,build ok h⟩

theorem Family.projects (q : Family P X mark seen) (le : m ≤ n) :
    program (program P (seen n)) (seen m) = program P (seen m) ∧
      execution (execution X (seen n)) (seen m) = execution X (seen m) :=
  nested _ _ (q.grows m n le)

/-- A single reversed edge already refutes the stronger notion, including
when the two events touch different locations and all final values match. -/
theorem inversion (ok : Consistent P X) (a : mark i m) (b : mark j n)
    (late : n < m) (edge : X.cause i j) : ¬ ∃ seen, Family P X mark seen :=
  fun h => Nat.not_le_of_lt late ((criterion ok).mp h i j m n a b (.cause edge (.refl j)))

#assert_proof_axioms backward
#assert_proof_axioms backedWindow
#assert_proof_axioms pastWindow
#assert_proof_axioms build
#assert_proof_axioms Family.least
#assert_proof_axioms criterion
#assert_proof_axioms Family.projects
#assert_proof_axioms inversion
#print axioms criterion
end W2.Mask
