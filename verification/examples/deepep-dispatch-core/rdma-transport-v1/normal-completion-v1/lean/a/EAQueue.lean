import EARead

/-! Minimal all-word consumer, independent of V and the output bridge.
No site precondition is needed by queue callers. Unasked entries are
filled with the current value and have no associated load event. -/
namespace Q1.Progress.Evening
variable {a : Input} {u : Run a} {l : Launch} {v : Pair.Trace l}
  {c d : D} {i n : Nat} {w : Word} {k : L}

theorem unused (absent : ¬AtRead u i w k) :
    u.values i w k = w.value (u.cut i) := by
  unfold AtRead Run.site at absent
  simp only [Run.values,World.values,ite_eq_right absent]
  rfl

theorem Backed.total (h : Backed v n) (c : D) (lt : i < n) (w : Word) (k : L) :
    Origin (v.channel c) i w k := by
  by_cases ask : AtRead (v.channel c) i w k
  · exact h c i lt w k ask
  exact ⟨i,Nat.le_refl _,(unused ask).symm⟩

theorem Backed.head (h : Backed v n) (c d : D) (r : R) (lt : i < n) (k : L) :
    ∃ j, j ≤ i ∧ (((v.channel c).state j).ports d r).head =
      (v.channel c).values i (.nvlHead d r) k :=
  h.total c lt (.nvlHead d r) k

theorem Backed.tail (h : Backed v n) (c d : D) (r : R) (lt : i < n) (k : L) :
    ∃ j, j ≤ i ∧ (((v.channel c).state j).ports d r).tail =
      (v.channel c).values i (.nvlTail d r) k :=
  h.total c lt (.nvlTail d r) k

structure Queues (u : Run a) (d : D) (n : Nat) : Prop where
  posted : ∀ i, i < n → ∀ r k, ∃ j, j ≤ i ∧ ((u.state j).ports d r).tail =
    u.values i (.nvlTail d r) k
  returned : ∀ i, i < n → ∀ r k, ∃ j, j ≤ i ∧ ((u.state j).ports d r).head =
    u.values i (.nvlHead d r) k

theorem Backed.queues (h : Backed v n) (c d : D) : Queues (v.channel c) d n :=
  ⟨fun _ lt r => h.tail c d r lt,fun _ lt r => h.head c d r lt⟩

#assert_proof_axioms unused
#assert_proof_axioms Backed.total
#assert_proof_axioms Backed.queues
end Q1.Progress.Evening
