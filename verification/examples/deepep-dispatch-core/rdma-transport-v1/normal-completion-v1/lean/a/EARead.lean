import ProgressChannels

/-! History provider on the native clock. No imported projection, viability
or fairness theorem is needed. A birth is a strict value change (or cut
zero), not an identifier for a store that happens to have that value. -/
namespace Q1.Progress.Evening
variable {a : Input} {u : Run a} {l : Launch} {v : Pair.Trace l}
  {i j k n : Nat} {w : Word} {lane : L} {c : D}

def AtRead (u : Run a) (i : Nat) (w : Word) (lane : L) :=
  (u.state i).asks a lane (u.site i) = some w

def Origin (u : Run a) (i : Nat) (w : Word) (lane : L) :=
  ∃ j, j ≤ i ∧ w.value (u.cut j) = u.values i w lane

def Backed (v : Pair.Trace l) (n : Nat) :=
  ∀ c i, i < n → ∀ w lane, AtRead (v.channel c) i w lane → Origin (v.channel c) i w lane

def Current (v : Pair.Trace l) (n : Nat) :=
  ∀ c i, i < n → (v.channel c).values i = current ((v.channel c).cut i)

theorem Current.backed (h : Current v n) : Backed v n := by
  intro c i hi w lane _
  exact ⟨i,Nat.le_refl _,by rw [h c i hi]; rfl⟩

theorem Backed.before (h : Backed v n) (le : k ≤ n) : Backed v k :=
  fun c i hi => h c i (Nat.lt_of_lt_of_le hi le)

theorem monotone (u : Run a) (w : Word) (le : j ≤ k) :
    w.value (u.cut j) ≤ w.value (u.cut k) := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    apply Nat.le_trans ih
    have g := u.mono k
    cases w with
    | ready d s => exact (g.link d s).ready
    | credit d s => exact (g.link d s).applied
    | published d s => exact (g.link d s).published
    | nvlHead d r => exact (g.port d r).head
    | nvlTail d r => exact (g.port d r).tail
    | report d r s => exact (g.port d r).report s
    | retired d r =>
      cases bit : ((u.cut k).port d r).retired with
      | false => simp [Word.value,bit]
      | true => simp [Word.value,bit,(g.port d r).retired bit]

structure Birth (u : Run a) (i : Nat) (w : Word) (lane : L) (j : Nat) : Prop where
  earlier : j ≤ i
  value : w.value (u.cut j) = u.values i w lane
  first : ∀ k, k < j → w.value (u.cut k) < u.values i w lane

theorem Origin.birth (h : Origin u i w lane) :
    ∃ j, Birth u i w lane j := by
  obtain ⟨j,le,eq⟩ := h
  induction j with
  | zero => exact ⟨0,le,eq,fun k hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | succ j ih =>
    by_cases prev : w.value (u.cut j) = u.values i w lane
    · exact ih (by omega) prev
    have inc := monotone u w (Nat.le_succ j)
    exact ⟨j+1,le,eq,fun k lt => Nat.lt_of_le_of_lt
      (monotone u w (Nat.le_of_lt_succ lt)) (Nat.lt_of_le_of_ne (Nat.le_trans inc (Nat.le_of_eq eq)) prev)⟩

theorem Birth.unique (h : Birth u i w lane j) (g : Birth u i w lane k) : j = k := by
  by_cases lt : j < k
  · exact False.elim ((Nat.ne_of_lt (g.first j lt)) h.value)
  by_cases gt : k < j
  · exact False.elim ((Nat.ne_of_lt (h.first k gt)) g.value)
  omega

/-- The strictly increasing native transition is earlier than this read,
and cannot be assigned to the other channel, even at a shared tick. -/
theorem Birth.writer (h : Birth (v.channel c) i w lane (k+1)) :
    k < i ∧ (v.offer k).channel = c ∧
    w.value ((v.channel c).cut k) < w.value ((v.channel c).cut (k+1)) := by
  have step := h.first k (Nat.lt_succ_self _)
  rw [←h.value] at step
  refine ⟨h.earlier,?_,step⟩
  apply Classical.byContradiction
  intro diff
  have eq := Pair.isolated (v.step k) c diff
  exact Nat.ne_of_lt step (congrArg (fun x : World => w.value (x.cut (l.slice c))) eq.symm)

theorem Backed.lookup (h : Backed v n) (hi : i < n)
    (asked : AtRead (v.channel c) i w lane) :
    ∃ j, Birth (v.channel c) i w lane j ∧
      (∀ k, Birth (v.channel c) i w lane k → k = j) ∧
      (j = 0 ∨ ∃ t, j = t+1 ∧ t < i ∧ (v.offer t).channel = c ∧
        w.value ((v.channel c).cut t) < (v.channel c).values i w lane) := by
  obtain ⟨j,g⟩ := (h c i hi w lane asked).birth
  refine ⟨j,g,fun _ f => f.unique g,?_⟩
  cases j with
  | zero => exact .inl rfl
  | succ j =>
    obtain ⟨lt,ch,_⟩ := g.writer
    exact .inr ⟨j,rfl,lt,ch,g.first _ (Nat.lt_succ_self _)⟩

theorem Birth.stale (h : Birth u i w lane j) :
    u.values i w lane ≠ w.value (u.cut i) ↔
      ∃ k, j ≤ k ∧ k < i ∧ w.value (u.cut k) < w.value (u.cut (k+1)) := by
  constructor
  · intro changed
    apply Classical.byContradiction
    intro none
    have flat (t) (lo : j ≤ t) (hi : t ≤ i) :
        w.value (u.cut t) = w.value (u.cut j) := by
      induction lo with
      | refl => rfl
      | @step k lk ih =>
        have inc := monotone u w (Nat.le_succ k)
        have absent : ¬ w.value (u.cut k) < w.value (u.cut (k+1)) :=
          fun lt => none ⟨k,lk,hi,lt⟩
        exact (Nat.le_antisymm (Nat.le_of_not_gt absent) inc).trans (ih (by omega))
    exact changed (h.value.symm.trans (flat _ h.earlier (Nat.le_refl _)).symm)
  · rintro ⟨k,lo,hi,step⟩
    rw [←h.value]
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (monotone u w lo)
      (Nat.lt_of_lt_of_le step (monotone u w (Nat.succ_le_of_lt hi))))

#assert_proof_axioms Current.backed
#assert_proof_axioms Backed.lookup
#assert_proof_axioms Birth.stale
end Q1.Progress.Evening
