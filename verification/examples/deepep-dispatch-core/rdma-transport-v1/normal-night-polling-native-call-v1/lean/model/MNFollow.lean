import MNFrontRun

/-! Follow a possibly jumping propagation frontier one strict version
at a time. No predicted blackout or future lower bound occurs in
the transition rule. The input frontier is expressed in cut indices. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
open Q1.Progress.Evening (AtRead)
open Q1.Progress.Evening.Interval (floorAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
variable {a : Input} {u : Run a} {w : Word} {l : L} {i j k : Nat} {f : Nat → Nat}
open scoped Classical

structure Lead (u : Run a) (w : Word) (l : L) (r : Nat → Nat) : Prop where
  available : ∀ i, r i ≤ i
  monotone : ∀ i j, i ≤ j → r i ≤ r j
  eventually : Recurs u w l → ∀ j, ∃ t, w.value (u.cut j) ≤ w.value (u.cut (r t))

noncomputable def follow (u : Run a) (w : Word) (l : L) (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let j := follow u w l r i
    if yes : AtRead u i w l ∧ w.value (u.cut j) < w.value (u.cut (r i)) then
      Classical.choose (nextOfPending yes.2)
    else j

variable {r : Nat → Nat}
local notation "g" => follow u w l r

theorem followStep (i : Nat) :
    (g) (i+1) = (g) i ∨ AtRead u i w l ∧ NextWrite u w ((g) i) (r i) ((g) (i+1)) := by
  rw [follow]
  split
  next yes => exact .inr ⟨yes.1,Classical.choose_spec (nextOfPending yes.2)⟩
  next => exact .inl rfl

theorem Lead.limit (h : Lead u w l r) (i : Nat) : (g) i ≤ r i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    apply Nat.le_trans _ (h.monotone i (i+1) (Nat.le_succ _))
    rcases followStep (u := u) (w := w) (l := l) (r := r) i with same | hit
    · rw [same]; exact ih
    exact hit.2.available

theorem Lead.cursor (h : Lead u w l r) : Cursor u w l g := by
  refine ⟨rfl,?_⟩
  intro i
  rcases followStep (u := u) (w := w) (l := l) (r := r) i with same | ⟨ask,b⟩
  · exact .inl same
  exact .inr ⟨ask,b.later,Nat.le_trans b.available (h.available i),b.higher,b.gap⟩

theorem Lead.served (h : Lead u w l r) : Served u w l g := by
  intro often n debt
  obtain ⟨t,past⟩ := h.eventually often n
  obtain ⟨i,late,ask⟩ := often (max n t)
  have upper := Nat.le_trans past (Q1.Progress.Evening.monotone u w
    (h.monotone t i (Nat.le_trans (Nat.le_max_right _ _) late)))
  have ni : n ≤ i := Nat.le_trans (Nat.le_max_left _ _) late
  apply Classical.byContradiction
  intro denied
  have fixed : ∀ j, n ≤ j → (g) j = (g) n := by
    intro j after
    induction after with
    | refl => rfl
    | @step j ge ih =>
      exact (Nat.le_antisymm (Nat.le_of_not_gt (fun lt => denied ⟨j,ge,lt⟩))
        (h.cursor.mono (Nat.le_succ j))).trans ih
  have hit : AtRead u i w l ∧ w.value (u.cut ((g) i)) < w.value (u.cut (r i)) := by
    rw [fixed i ni]
    exact ⟨ask,Nat.lt_of_lt_of_le (debt n (Nat.le_refl _)) upper⟩
  apply denied
  refine ⟨i,ni,?_⟩
  rw [follow]
  rw [dite_eq_left hit]
  exact (Classical.choose_spec (nextOfPending hit.2)).later

#assert_proof_axioms followStep
#assert_proof_axioms Lead.limit
#assert_proof_axioms Lead.cursor
#assert_proof_axioms Lead.served
#print axioms Lead.served
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
