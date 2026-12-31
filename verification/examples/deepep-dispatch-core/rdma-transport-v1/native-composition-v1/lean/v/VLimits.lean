import VOptimal

/-! Sharp worst-case counts on reachable scans. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {a : Input} {u : Run a} {d : D} {n : Nat}

theorem zeroPhase (init : u.state 0 = World.initial a) (d n) :
    phase (board u d n) = 0 → Aligned (board u d n) := by
  induction n with
  | zero =>
    intro _
    unfold board
    rw [init]
    exact whenEmpty rfl rfl
  | succ i ih =>
    intro eq
    by_cases site : u.site i = .scan d
    · unfold board at eq ⊢
      rw [scanAt site] at eq ⊢
      cases live : ((u.state i).scan d).exited with
      | true =>
        simp only [Scanner.tick,live,↓reduceIte]
        exact stopped init d i live
      | false =>
        by_cases lo : ((u.state i).scan d).cursor < 8
        · rw [(phase_next live lo _ _).1] at eq
          omega
        cases empty : ((u.state i).scan d).empty with
        | true =>
          have off : ((u.state i).scan d).flags = none := by
            cases f : ((u.state i).scan d).flags with
            | none => rfl
            | some x => exact False.elim (lo (possible u d init i _ f))
          simp only [Scanner.tick,live,Bool.false_eq_true,lo,↓reduceIte,Scanner.finish,empty]
          exact whenEmpty (b := {(u.state i).scan d with exited := true}) empty off
        | false =>
          simp only [Scanner.tick,live,Bool.false_eq_true,lo,↓reduceIte,Scanner.finish,empty]
          exact whenEmpty rfl rfl
    · unfold board at eq ⊢
      rw [scanStable site] at eq ⊢
      exact ih eq

theorem freshBound (init : u.state 0 = World.initial a) (h : Viable .fresh u d n) :
    (repair .fresh (u.state n) d).length ≤ 14 := by
  refine ((cost_iff .fresh d (board u d n) ((u.state n).ports d) 14).mp ?_).2
  by_cases zero : phase (board u d n) = 0
  · exact .inl (zeroPhase init d n zero)
  rcases h.2 with good | ⟨j,le,can⟩
  · exact .inl good
  exact .inr ⟨j,le,can,by unfold board at *; omega⟩

theorem historyBound (h : Viable .history u d n) :
    (repair .history (u.state n) d).length ≤ 2 := by
  refine ((cost_iff .history d (board u d n) ((u.state n).ports d) 2).mp ?_).2
  rcases h.2 with good | ⟨j,le,_⟩
  · exact .inl good
  let b := board u d n
  have small : phase b ≤ 2 * j.val := le
  let r : R := ⟨(phase b + 1)/2,by omega⟩
  exact .inr ⟨r,by change phase b ≤ 2 * ((phase b + 1)/2); omega,.inl rfl,
    by change 2 * ((phase b + 1)/2) + 1 ≤ phase b + 2; omega⟩

#assert_proof_axioms zeroPhase
#assert_proof_axioms freshBound
#assert_proof_axioms historyBound
end Q1.Progress.Viability
