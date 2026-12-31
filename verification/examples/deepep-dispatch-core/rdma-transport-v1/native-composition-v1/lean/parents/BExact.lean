import BReader

/-! A lower bound derived from A's actual observation provenance.
Applies to arbitrary finite F2 histories including zero/stuttering refinements. -/
namespace Q1.Progress.Native
variable {n : Nat} {g : ForwardCredit.Spec n} {z : ForwardCredit.State n}

theorem traceOf (run : ForwardCredit.Reached g z) :
    ∃ fs, ForwardCredit.Run g z fs := by
  induction run with
  | initial => exact ⟨[],.initial⟩
  | step _ event ih =>
    obtain ⟨fs,prior⟩ := ih
    obtain ⟨op,edge⟩ := event
    exact ⟨_,prior.append edge⟩

theorem observationGap (ok : ForwardCredit.Valid g) (run : ForwardCredit.Reached g z)
    (w : ForwardCredit.Warp) (pos : 0 < z.observed w) : g.chunk ≤ z.observed w := by
  obtain ⟨fs,past⟩ := traceOf run
  obtain ⟨x,j,i,l,src⟩ := ForwardCredit.origin ok past pos
  have close := past.edge_at j
  rw [src.commit] at close
  have adv := ((CommVerify.Readers.History.valid ok.positive
    (ForwardCredit.history ok (past.before_at i))).saved x src.fromIssue).advances
  rw [src.pre,src.post] at adv
  have inc := (ForwardCredit.advanced ok close adv).2.2.2
  change g.chunk ≤ (z.cache w).payment.amount
  rw [src.amount,src.post]
  exact Nat.le_trans (Nat.le_add_left _ _) inc

theorem incompatible {a : Input} {k : ForwardCredit.Key} {s : S}
    {z : ForwardCredit.State 8} (run : ForwardCredit.Reached ((spec a k).column s) z)
    (w : ForwardCredit.Warp) : z.observed w ≠ 1 := by
  intro one
  have bound : 2 ≤ z.observed w := observationGap (well a k s) run w (by omega)
  omega

#assert_proof_axioms traceOf
#assert_proof_axioms observationGap
#assert_proof_axioms incompatible
end Q1.Progress.Native
