import AHStream

/-! A stream grown from cold with arbitrary choices need not hit a specified
finite F2 path. Preserve even the prescribed segmentation at every old cut. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {a : Input} {u v : Run a} {c d : D} {n i : Nat} {t : P} {fs : List Global}

/-- A caller may pin an entire consistent finite family, without a future. -/
structure Frozen (u : Run a) (c d : D) (n : Nat) where
  point : ∀ i, i ≤ n → Point u c d i
  start : (point 0 (Nat.zero_le _)).atCut = cold a c d ∧ (point 0 (Nat.zero_le _)).frames = []
  steps : ∀ i, (h : i < n) → Follows (point i (Nat.le_of_lt h)) (point (i+1) h)

def Frozen.last (p : Frozen u c d n) := p.point n (Nat.le_refl n)

def Frozen.snoc (p : Frozen u c d n) (q : Point u c d (n+1)) (i : Nat) (le : i ≤ n+1) :
    Point u c d i :=
  if h : i ≤ n then p.point i h else (show n+1 = i from by omega) ▸ q

theorem Frozen.old (p : Frozen u c d n) (q : Point u c d (n+1)) (h : i ≤ n) :
    p.snoc q i (Nat.le_succ_of_le h) = p.point i h := by simp [snoc,h]

theorem Frozen.newest (p : Frozen u c d n) (q : Point u c d (n+1)) :
    p.snoc q (n+1) (Nat.le_refl _) = q := by
  simp [snoc]
  intro h
  omega

def Frozen.add (p : Frozen u c d n) (q : Point u c d (n+1)) (step : Follows p.last q) :
    Frozen u c d (n+1) where
  point := p.snoc q
  start := by rw [p.old q (Nat.zero_le _)]; exact p.start
  steps := by
    intro i h
    by_cases hi : i < n
    · rw [p.old q (Nat.le_of_lt hi),p.old q hi]
      exact p.steps i hi
    have eq : i = n := by omega
    subst i
    rw [p.old q (Nat.le_refl _),p.newest q]
    exact step

/-- An arbitrary existing Coupled proof admits at least one such segmentation. -/
theorem freeze (path : Coupled u c d n t fs) :
    ∃ p : Frozen u c d n, p.last.atCut = t ∧ p.last.frames = fs := by
  induction path with
  | initial init =>
    let p : Frozen u c d 0 :=
      { point := fun i le => (Nat.eq_zero_of_le_zero le).symm ▸
          (⟨cold a c d,[],.initial init⟩ : Point u c d 0)
        start := ⟨rfl,rfl⟩
        steps := fun _ h => False.elim (Nat.not_lt_zero _ h) }
    exact ⟨p,rfl,rfl⟩
  | @more i x xs y ys old segment snap labels ih =>
    obtain ⟨p,state,frames⟩ := ih
    let q : Point u c d (i+1) := ⟨y,xs ++ ys,.more old segment snap labels⟩
    have follow : Follows p.last q := by
      refine ⟨ys,?_,?_,labels⟩
      · rw [frames]
      · rw [state]; exact segment
    refine ⟨p.add q follow,?_⟩
    change (p.snoc q (i+1) (Nat.le_refl _)).atCut = y ∧ (p.snoc q (i+1) (Nat.le_refl _)).frames = _
    rw [p.newest q]
    exact ⟨rfl,rfl⟩

def Frozen.transport (p : Frozen u c d n) (same : Same u v n) : Frozen v c d n where
  point i le := ⟨(p.point i le).atCut,(p.point i le).frames,
    (p.point i le).paired.transfer (same.restrict le)⟩
  start := p.start
  steps := by
    intro i hi
    obtain ⟨xs,e,seg,lab⟩ := p.steps i hi
    exact ⟨xs,e,seg,fun s => (lab s).trans (same.labels hi d s)⟩

noncomputable def Frozen.growFrom (p : Frozen u c d n) (ok : ∀ j, ReadAt u d j) :
    ∀ i, Point u c d i
  | 0 => p.point 0 (Nat.zero_le _)
  | i+1 => if h : i+1 ≤ n then p.point (i+1) h
    else ((p.growFrom ok i).advance (ok i)).choose

theorem Frozen.kept (p : Frozen u c d n) (ok : ∀ j, ReadAt u d j) (le : i ≤ n) :
    p.growFrom ok i = p.point i le := by
  cases i with
  | zero => rfl
  | succ i => rw [growFrom,dite_eq_left le]

noncomputable def Frozen.series (p : Frozen u c d n) (ok : ∀ j, ReadAt u d j) : Stream u c d where
  point := p.growFrom ok
  initial := p.start
  follows := by
    intro i
    by_cases hi : i+1 ≤ n
    · rw [p.kept ok (Nat.le_of_lt hi),p.kept ok hi]
      exact p.steps i hi
    · simp only [growFrom,dite_eq_right hi]
      exact ((p.growFrom ok i).advance (ok i)).choose_spec

def Preserves (u v : Run a) (c d : D) (n : Nat) : Prop :=
  ∀ p : Frozen u c d n, ∃ s : Stream v c d, ∀ i, (le : i ≤ n) →
    (s.point i).atCut = (p.point i le).atCut ∧ (s.point i).frames = (p.point i le).frames

theorem anchored (same : Same u v n) (ok : ∀ i, ReadAt v d i) :
    Preserves u v c d n := by
  intro p
  let q := p.transport same
  refine ⟨q.series ok,?_⟩
  intro i le
  change (q.growFrom ok i).atCut = _ ∧ (q.growFrom ok i).frames = _
  rw [q.kept ok le]
  exact ⟨rfl,rfl⟩

/-- The same stream witnesses every later completion index. -/
theorem Preserves.path (h : Preserves u v c d n) (path : Coupled u c d n t fs) :
    ∃ s : Stream v c d, (s.point n).atCut = t ∧ (s.point n).frames = fs ∧
      ∀ j, n ≤ j → ∃ xs, Coupled v c d j (s.point j).atCut (fs ++ xs) ∧
        Segment a c d t (s.point j).atCut xs := by
  obtain ⟨p,st,log⟩ := freeze path
  obtain ⟨s,kept⟩ := h p
  have a1 := (kept n (Nat.le_refl _)).1.trans st
  have a2 := (kept n (Nat.le_refl _)).2.trans log
  refine ⟨s,a1,a2,?_⟩
  intro j hj
  obtain ⟨xs,eq,seg⟩ := s.later hj
  rw [a1] at seg
  rw [a2] at eq
  exact ⟨xs,by rw [←eq]; exact (s.point j).paired,seg⟩

#assert_proof_axioms freeze
#assert_proof_axioms anchored
#assert_proof_axioms Preserves.path
end Q1.Progress.Viability
