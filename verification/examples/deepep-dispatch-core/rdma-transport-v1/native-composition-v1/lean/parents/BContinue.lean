import BPrefix

/-! Extend a finite attempt tape by a fair continuation. No existing choice
or sample is replaced. No success is required of the supplied tape. -/
namespace Q1.Progress.Native

section Extension
variable {E : Type}
def retain (h : List E) (rest : Nat → E) (j : Nat) :=
  if ok : j < h.length then h[j] else rest j

theorem kept (h : List E) (rest : Nat → E) :
    tape (retain h rest) h.length = h := by
  apply List.ext_getElem (tape_length _ _)
  intro i _ hi
  simp [tape,retain,hi]

theorem past (h : List E) (rest : Nat → E) {i : Nat} (stop : h.length ≤ i) :
    retain h rest i = rest i := by
  simp [retain,Nat.not_lt_of_ge stop]

/-- Least changing edge in a witnessed finite interval, including nonmonotone data. -/
theorem boundary {f : Nat → E} {i j : Nat} (le : i ≤ j) (changed : f j ≠ f i) :
    ∃ t, i ≤ t ∧ t < j ∧ (∀ k, i ≤ k → k ≤ t → f k = f i) ∧ f (t+1) ≠ f t := by
  suffices search : ∀ n, i ≤ n → (∃ v, i ≤ v ∧ v ≤ n ∧ f v ≠ f i) →
      ∃ t, i ≤ t ∧ t < n ∧ (∀ k, i ≤ k → k ≤ t → f k = f i) ∧ f (t+1) ≠ f t from
    search j le ⟨j,le,Nat.le_refl _,changed⟩
  intro n lo
  induction lo with
  | refl =>
    rintro ⟨r,hr,hi,bad⟩
    exact (bad (congrArg f (by omega))).elim
  | @step k live ih =>
    rintro ⟨r,hr,hi,bad⟩
    by_cases all : ∀ v, i ≤ v → v ≤ k → f v = f i
    · have e : r = k+1 := by
        have h : ¬ r ≤ k := fun le => bad (all r hr le)
        omega
      subst r
      exact ⟨k,live,Nat.lt_succ_self _,all,fun eq => bad (eq.trans (all k live (Nat.le_refl _)))⟩
    · have prev : ∃ v, i ≤ v ∧ v ≤ k ∧ f v ≠ f i := by
        apply Classical.byContradiction
        intro no
        exact all fun v l h => Classical.byContradiction fun ne => no ⟨v,l,h,ne⟩
      obtain ⟨t,a,b,c,d⟩ := ih prev
      exact ⟨t,a,by omega,c,d⟩
end Extension

section Single
variable {a : Input} {x : World} {h : List Attempt}

def roundChoice (a : Input) (i : Nat) := fresh (cycle (roster a) .idle i)

def single (a : Input) (h : List Attempt) : Run a :=
  driveRun (x := World.initial a) .initial (retain h (roundChoice a))

theorem singleFair (a : Input) (h : List Attempt) : (single a h).Fair := by
  let u := single a h
  have after (i) (hi : h.length ≤ i) : u.offer i = roundChoice a i := past _ _ hi
  have all (w) : u.FairKind w := by
    intro k _ i active
    have member := listed (active i (Nat.le_refl _))
    obtain ⟨j,hj,site⟩ := repeats .idle member (max h.length i)
    refine ⟨j,by omega,?_⟩
    change (u.offer j).site = k
    rw [after j (by omega)]
    exact site
  refine ⟨all _,?_,all _,all _⟩
  intro word lane _
  refine ⟨h.length,fun i hi _ => ?_⟩
  change u.values i word lane = _
  rw [Run.values,after i hi]
  exact World.latestLane _ _ _ _ _ rfl

theorem retained (ran : Prefix a h x) :
    let u := single a h
    u.state 0 = World.initial a ∧ tape u.offer h.length = h ∧ u.state h.length = x := by
  have saved := kept h (roundChoice a)
  have path := every (single a h) rfl h.length
  change Prefix a (tape (retain h (roundChoice a)) h.length) _ at path
  rw [saved] at path
  exact ⟨rfl,saved,Option.some.inj (path.symm.trans ran)⟩

theorem changeOn (u : Run a) (fair : u.Fair) (n : Nat) (off : ¬ Complete a (u.cut n)) :
    ∃ i, n ≤ i ∧ (∀ j, n ≤ j → j ≤ i → u.cut j = u.cut n) ∧
      Grows (u.cut i) (u.cut (i+1)) ∧ u.cut (i+1) ≠ u.cut i := by
  obtain ⟨k,after⟩ := fair.terminates
  have diff : u.cut (max n k) ≠ u.cut n := by
    intro same
    exact off (same ▸ after (max n k) (Nat.le_max_right _ _))
  obtain ⟨i,late,_,eq,ne⟩ := boundary (Nat.le_max_left _ _) diff
  exact ⟨i,late,eq,u.mono i,ne⟩

end Single

#assert_proof_axioms kept
#assert_proof_axioms boundary
#assert_proof_axioms singleFair
#assert_proof_axioms retained
#assert_proof_axioms changeOn
end Q1.Progress.Native
