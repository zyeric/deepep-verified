import BStrict

/-! Count effective edges in a window of native time, without deleting
attempts from either execution. The bound applies even to an unfair suffix. -/
namespace Q1.Progress.Native.Joint.Potential
variable {B : Launch} {v : Pair.Trace B} {t n i : Nat}

def useful (v : Pair.Trace B) (i : Nat) :=
  decide (weight B (v.state i) < weight B (v.state (i+1)))

def changes (v : Pair.Trace B) (t n : Nat) :=
  ((List.range n).map (fun j => t+j)).filter (useful v)

theorem listed (v : Pair.Trace B) (t n i : Nat) :
    i ∈ changes v t n ↔ t ≤ i ∧ i < t+n ∧ ∃ c, Effective v c i := by
  simp only [changes,List.mem_filter,List.mem_map,List.mem_range,useful,decide_eq_true_eq,strict]
  constructor
  · rintro ⟨⟨j,small,rfl⟩,step⟩
    exact ⟨by omega,by omega,step⟩
  · rintro ⟨lo,hi,step⟩
    exact ⟨⟨i-t,by omega,by omega⟩,step⟩

theorem each (init : v.state 0 = Pair.initial B) (t n i : Nat) :
    i ∈ changes v t n ↔ t ≤ i ∧ i < t+n ∧ Advance v (v.offer i).channel i := by
  rw [listed,← strict,recognized init]

theorem count (v : Pair.Trace B) (t n : Nat) :
    weight B (v.state t) + (changes v t n).length ≤ weight B (v.state (t+n)) := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    have more : weight B (v.state (t+n)) ≤ weight B (v.state (t+n+1)) :=
      (monotone v (Nat.le_succ (t+n))).le
    rw [show t+n.succ = t+n+1 by omega]
    have follow : changes v t (n+1) =
        changes v t n ++ ([t+n].filter (useful v)) := by
      rw [changes,List.range_succ,List.map_append,List.filter_append]; rfl
    rw [follow,List.length_append]
    by_cases rise : weight B (v.state (t+n)) < weight B (v.state (t+n+1))
    · simp only [List.filter_cons,useful,decide_eq_true rise,ite_true,List.filter_nil,List.length_cons,
        List.length_nil]
      omega
    · simp only [List.filter_cons,useful,decide_eq_false rise,Bool.false_eq_true,
        ite_false,List.filter_nil,List.length_nil]
      omega

theorem atTime (v : Pair.Trace B) (n : Nat) : weight B (v.state n) ≤ budget B := by
  obtain ⟨p,reached⟩ := globalReach.mp v.origin
  exact upper ((joinRun reached).safety n).1

theorem bounded (v : Pair.Trace B) (t n : Nat) :
    weight B (v.state t) + (changes v t n).length ≤ budget B :=
  Nat.le_trans (count v t n) (atTime v _)

theorem attained (done : End v (t+n)) :
    weight B (v.state t) + (changes v t n).length + 2 * slack B (v.state (t+n)) ≤ budget B := by
  have hi := count v t n
  have exactEnd := (sharp done).1
  omega

#assert_proof_axioms listed
#assert_proof_axioms each
#assert_proof_axioms count
#assert_proof_axioms atTime
#assert_proof_axioms bounded
#assert_proof_axioms attained
end Q1.Progress.Native.Joint.Potential
