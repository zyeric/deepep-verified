import BEvents

/-! Decompose one actual attempt. No fairness or successful action presumed.
An enqueue on a scan and a separate grant application are distinct edges. -/
namespace Q1.Progress.Native
open N9.CoordinatorWindow.Projected (activeLane)
variable {a : Input} {x y : World} {o : Attempt} {d : D} {s : S} {r : R} {t i : Nat}

structure Frame (a : Input) (x : World) (o : Attempt) (y : World) : Prop where
  before : World.Reach a x
  after : World.Reach a y
  move : World.Move a x y
  tx : ∀ s, y.tx s = (x.tx s).attempt a s (x.heads s) (o.site.tx (x.values a o) s)
  port : ∀ d r, y.endp d r = (x.endp d r).tick a d r (x.tails d) (o.site.port (x.values a o) d r)
  board : ∀ d, y.scan d = if o.site = .scan d then
       (x.scan d).tick (x.ports d) (scanRead (x.values a o) d) else x.scan d
  wire : ∀ d s, y.wire d s =
    ((x.wire d s).attempt (a.total d s) (x.ready d s) (o.site.wire (x.values a o) d s)).credit
       ((x.scan d).issued s) ((y.scan d).issued s)

theorem frame (hx : World.Reach a x) (edge : World.tick a o x = some y) : Frame a x o y := by
  obtain ⟨hy,m⟩ := next hx edge
  obtain rfl := Option.some.inj edge
  exact ⟨hx,hy,m,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

namespace Frame
variable (f : Frame a x o y)
include f

theorem scanOff (off : o.site ≠ .scan d) : y.scan d = x.scan d := by
  rw [f.board,ite_eq_right off]

theorem issued (rise : (x.scan d).issued s < (y.scan d).issued s) :
    o.site = .scan d ∧
    (y.wire d s).grants = (x.wire d s).grants ++ [(y.scan d).issued s] := by
  have fire : o.site = .scan d :=
    Classical.byContradiction fun off => (Nat.ne_of_lt rise)
      (congrArg (fun q : Scanner => q.issued s) (f.scanOff off).symm)
  refine ⟨fire,?_⟩
  rw [f.wire]
  simp [fire,Site.wire,Wire.attempt,Wire.credit,rise]

theorem data (d s) :
    let wire := x.wire d s
    let now := y.wire d s
    let advance := wire.attempt (a.total d s) (x.ready d s) (o.site.wire (x.values a o) d s)
    (now.sent = advance.sent ∧ now.published = advance.published ∧
      now.applied = advance.applied ∧ now.data = advance.data) := by
  rw [f.wire]
  simp only [Wire.sent_credit,Wire.pub_credit,Wire.applied_credit,true_and]
  unfold Wire.credit
  split <;> rfl

theorem applied (up : (x.wire d s).applied < (y.wire d s).applied) :
    o.site = .apply d s ∧
    (x.wire d s).grants = (y.wire d s).applied :: (y.wire d s).grants := by
  have after := (f.data d s).2.2.1
  have site : o.site = .apply d s := by
    rw [after] at up
    have act : o.site.wire (x.values a o) d s = .apply := by
      generalize o.site.wire (x.values a o) d s = op at up ⊢
      cases op <;> simp only [Wire.attempt] at up <;> try rfl
      all_goals (try split at up) <;> exact (Nat.lt_irrefl _ up).elim
    cases h : o.site <;> simp only [h,Site.wire] at act <;> try contradiction
    all_goals split at act <;> simp_all
  refine ⟨site,?_⟩
  rw [f.wire,f.scanOff (d := d) (by simp [site]),site]
  rw [after,site] at up
  simp only [Site.wire,and_self,ite_true,Wire.attempt,Wire.credit,Nat.lt_irrefl,ite_false] at up ⊢
  cases h : (x.wire d s).grants <;> simp_all

end Frame

/-- Exactly the release of an already held ticket can change coverage. -/
theorem cover_mark {l : Lane} {permit : Nat → Prop} {head : Nat}
    (v : l.Sound permit) (credit : head ≤ l.board.ready)
    (room : ∀ i, permit i → i < head+4) {j : Nat}
    (miss : ¬ l.board.covers i) (full : (l.mark j).board.covers i) :
    l.held = some j ∧ j = i ∧ (l.mark j).held = none ∧
    ∀ k, (l.mark j).board.covers k ↔ l.board.covers k ∨ k = i := by
  by_cases old : l.board.covers j
  · simp [Lane.mark,old,miss] at full
  cases held : l.held with
  | none => simp [Lane.mark,old,held,miss] at full
  | some owner =>
    by_cases eq : owner = j
    · subst owner
      obtain ⟨b,orig,_,exactly⟩ := v.update credit room (v.holder _ held).1 old
      have eq : l.mark j = ⟨b,none⟩ := by simp [Lane.mark,old,held,orig]
      rw [eq] at full ⊢
      have hit := ((exactly i).mp full).resolve_left miss
      exact ⟨rfl,hit.symm,rfl,fun k => by rw [hit]; exact exactly k⟩
    · simp [Lane.mark,old,held,eq,miss] at full

#assert_proof_axioms frame
#assert_proof_axioms Frame.issued
#assert_proof_axioms Frame.applied
#assert_proof_axioms cover_mark
end Q1.Progress.Native
