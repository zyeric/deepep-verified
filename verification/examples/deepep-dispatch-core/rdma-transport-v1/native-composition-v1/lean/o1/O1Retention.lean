import O1Native
import O1Turnover

/-! The earlier RDMA payload is live until its actual fullWait. The
bound is per row. The output slot is pinned until finishRead instead.
These are two separate model intervals, with different ticket spaces. -/
namespace Q1.Progress.Output
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
  {q j b i k p l f n t : Nat}

theorem Path.retained (h : Path u d r s q j b i k p l f)
    (lo : b ≤ n) (hi : n ≤ k) :
    CreditBridge.present (u.state n) d s q ∧
    ∀ t, t ∈ a.tokens d s → q < a.ticket d s t → q%4 = a.ticket d s t%4 →
      ((u.state n).tx s).packed t = false := by
  obtain ⟨head,issued,reported,_⟩ := Native.chain (u.reached n) d r s
  have lower : (u.state n).heads s d ≤ q :=
    Nat.le_trans head (Nat.le_trans issued (Nat.le_trans reported
      (Nat.le_trans ((monotone u d r s).2.2 n k hi) h.waitCross.1)))
  have upper : q < (u.state n).tails d s :=
    Nat.lt_of_lt_of_le (beforeInspect h.inspect) ((u.grows lo).link d s).published
  exact ⟨CreditBridge.resident (u.sound n) lower upper,fun t mem old slot =>
    (Native.Joint.exclusive (u := u) (f := n) lower old slot).2.2.2 t mem rfl⟩

theorem Path.beforePacking (h : Path u d r s q j b i k p l f)
    (pack : Native.Packed (u.state n) (u.state (n+1)) s t)
    (hit : t ∈ a.tokens d s) (old : q < a.ticket d s t)
    (same : q%4 = a.ticket d s t%4) :
    k < n ∧ q/4 < a.ticket d s t/4 := by
  have report := (Native.earlierDone (Native.frame (u.reached n) (u.step n)) pack hit old same).2.2 r
  have safe : q < closed u d r s n := Nat.lt_of_lt_of_le report
    (Native.chain (u.reached n) d r s).2.2.1
  exact ⟨crosses (monotone u d r s).2.2 h.waitCross safe,by omega⟩

variable {B : Launch} {v : Pair.Trace B} {e g : Item} {x y : Clocks} {m : Nat} {r' : R}

theorem Line.rdmaReuse (h : Line v d r n e x) (z : Line v d r' m g y)
    (c : e.point.channel = g.point.channel) (s : e.source = g.source)
    (old : e.ticket < g.ticket) (slot : e.ticket%4 = g.ticket%4) :
    x.wait < y.pack ∧ e.ticket/4 < g.ticket/4 := by
  have a := h.path
  rw [c,s] at a
  rw [← z.observed.locate] at old slot ⊢
  exact a.beforePacking z.installation.pack z.observed.member old slot

theorem Line.nvlReuse (h : Line v d r n e x) (z : Line v d r m g y)
    (c : e.point.channel = g.point.channel)
    (old : e.point.index < g.point.index) (slot : e.point.index%4 = g.point.index%4) :
    x.finish < y.copy ∧ e.point.index/4 < g.point.index/4 := by
  have a := h.path
  rw [c] at a
  have later := a.reuse z.path.copy old slot
  exact ⟨later.1,later.2.2⟩

#assert_proof_axioms Path.retained
#assert_proof_axioms Path.beforePacking
#assert_proof_axioms Line.rdmaReuse
#assert_proof_axioms Line.nvlReuse
#print axioms Line.rdmaReuse
end Q1.Progress.Output
