import MNFrontStep

/-! Weak service is for one unfinished delivery, not for the read
result. Infinite polls of a word are a condition, not a conclusion.
The progress argument below does not assume a legal read history. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
open Q1.Progress.Evening (AtRead)
open Q1.Progress.Evening.Interval (floorAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
variable {a : Input} {u : Run a} {w : Word} {l : L} {i j k : Nat} {f : Nat → Nat}

def Recurs (u : Run a) (w : Word) (l : L) :=
  ∀ n, ∃ i, n ≤ i ∧ AtRead u i w l

def Served (u : Run a) (w : Word) (l : L) (f : Nat → Nat) :=
  Recurs u w l → ∀ n, (∀ i, n ≤ i → w.value (u.cut (f i)) < w.value (u.cut i)) →
    ∃ i, n ≤ i ∧ f i < f (i+1)

/-- A prefix is eventually covered if the requesting observer keeps polling.
One poll step need not cover more than the next queued write. -/
theorem catches (h : Cursor u w l f) (fair : Served u w l f)
    (often : Recurs u w l) (j : Nat) :
    ∃ n, ∀ i, n ≤ i → w.value (u.cut j) ≤ w.value (u.cut (f i)) := by
  induction j with
  | zero =>
    exact ⟨0,fun i _ => Q1.Progress.Evening.monotone u w (Nat.zero_le (f i))⟩
  | succ j ih =>
    obtain ⟨a0,prior⟩ := ih
    by_cases hit : ∃ i, w.value (u.cut (j+1)) ≤ w.value (u.cut (f i))
    · obtain ⟨n,b⟩ := hit
      exact ⟨n,fun _ le => Nat.le_trans b (Q1.Progress.Evening.monotone u w (h.mono le))⟩
    have low (i : Nat) : w.value (u.cut (f i)) < w.value (u.cut (j+1)) :=
      Nat.lt_of_not_ge (fun ge => hit ⟨i,ge⟩)
    obtain ⟨i,ge,step⟩ := fair often (max a0 (j+1)) (fun i big =>
      Nat.lt_of_lt_of_le (low i) (Q1.Progress.Evening.monotone u w (Nat.le_trans (Nat.le_max_right _ _) big)))
    have back : w.value (u.cut j) ≤ w.value (u.cut (f i)) :=
      prior i (Nat.le_trans (Nat.le_max_left _ _) ge)
    rcases h.step i with same | change
    · exact False.elim ((Nat.ne_of_lt step) same.symm)
    have moves := Nat.lt_of_le_of_lt back change.2.higher
    have next : j < f (i+1) :=
      Nat.lt_of_not_ge (fun le => Nat.not_lt_of_ge (Q1.Progress.Evening.monotone u w le) moves)
    exact False.elim (hit ⟨i+1,Q1.Progress.Evening.monotone u w next⟩)

/-- Conversely, a permanently outstanding backlog cannot have a stuck
cursor if every earlier prefix is eventually covered on recurring reads. -/
theorem served_iff (h : Cursor u w l f) :
    Served u w l f ↔ (Recurs u w l → ∀ j, ∃ n, ∀ i, n ≤ i →
      w.value (u.cut j) ≤ w.value (u.cut (f i))) := by
  constructor
  · exact fun service often j => catches h service often j
  intro cover often n debt
  obtain ⟨t,atTime⟩ := cover often n
  apply Classical.byContradiction
  intro none
  have fixed : ∀ i, n ≤ i → f i = f n := by
    intro i ge
    induction ge with
    | refl => rfl
    | @step i hi ih =>
      have eq : f (i+1) = f i := Nat.le_antisymm
        (Nat.le_of_not_gt (fun lt => none ⟨i,hi,lt⟩))
        (h.mono (Nat.le_succ _))
      exact eq.trans ih
  have past := atTime (max n t) (Nat.le_max_right _ _)
  rw [fixed (max n t) (Nat.le_max_left _ _)] at past
  exact Nat.not_lt_of_ge past (debt n (Nat.le_refl _))

theorem converges (h : Cursor u w l f) (fair : Served u w l f)
    (admits : Admits u w l f) (stable : Fixed (fun i => w.value (u.cut i))) :
    Eventually (fun i => AtRead u i w l → u.values i w l = w.value (u.cut i)) := by
  by_cases often : Recurs u w l
  · obtain ⟨a0,limit⟩ := stable
    obtain ⟨n,covered⟩ := catches h fair often a0
    refine ⟨max n a0,?_⟩
    intro i hi ask
    have after := Nat.le_trans (Nat.le_max_right n a0) hi
    have hit := covered i (Nat.le_trans (Nat.le_max_left n a0) hi)
    exact Nat.le_antisymm (Q1.Progress.Evening.Interval.upper u i w l)
      (Nat.le_trans (Nat.le_of_eq (limit i a0 after (Nat.le_refl _)))
        (Nat.le_trans hit ((admits_iff h).mp admits i ask)))
  apply Classical.byContradiction
  intro denied
  apply often
  intro n
  apply Classical.byContradiction
  intro absent
  exact denied ⟨n,fun i ge ask => False.elim (absent ⟨i,ge,ask⟩)⟩

def Queue (u : Run a) (w : Word) (l : L) :=
  ∃ f, Cursor u w l f ∧ Served u w l f ∧ Admits u w l f

theorem visibility (h : ∀ w l, Queue u w l) : u.Visible := by
  intro w l stable
  obtain ⟨_,cursor,serve,reads⟩ := h w l
  exact converges cursor serve reads stable

#assert_proof_axioms catches
#assert_proof_axioms served_iff
#assert_proof_axioms converges
#assert_proof_axioms visibility
#print axioms visibility
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
