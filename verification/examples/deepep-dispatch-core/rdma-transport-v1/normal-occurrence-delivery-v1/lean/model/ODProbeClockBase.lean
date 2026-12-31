import NWPosting

/-! Retired-bit reads at supplied historical cuts. The independent input
is a per-lane proposed cut, not a result of the current read. A scanner
with pending work may ask a still-empty owner to consult initialization.
With no pending work it can let that owner read as early as the entire
group. Nonowners retain their own bounded proposals. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ProbeClock
open N9.CoordinatorWindow.Projected (activeLane)
open Q1.Progress.Evening (AtRead monotone)
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

abbrev Plan := D → D → Nat → L → Nat

def first (i : Nat) (q : L → Nat) : List L → Nat
  | [] => i
  | l :: ls => min (q l) (first i q ls)

theorem firstBound (i : Nat) (q : L → Nat) (ls : List L) :
    first i q ls ≤ i ∧ ∀ l ∈ ls, first i q ls ≤ q l := by
  induction ls with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons l ls ih =>
    rw [first]
    refine ⟨Nat.le_trans (Nat.min_le_right _ _) ih.1,?_⟩
    intro k atK
    rcases List.mem_cons.mp atK with rfl | later
    · exact Nat.min_le_left _ _
    exact Nat.le_trans (Nat.min_le_right _ _) (ih.2 k later)

def select (b : L → Bool) (i : Nat) (q : L → Nat) (l : L) : Nat :=
  if b l = true ∧ (∃ s : S, l = activeLane s) then
    if ∃ k, b k ≠ true then 0 else first i q (List.finRange 32)
  else min i (q l)

theorem past (b : L → Bool) (i : Nat) (q : L → Nat) (l : L) :
    select b i q l ≤ i := by
  unfold select
  split
  · split
    · exact Nat.zero_le _
    exact (firstBound i q _).1
  exact Nat.min_le_left _ _

theorem earlier (b : L → Bool) (i : Nat) (q : L → Nat) (s : S)
    (gap : b (activeLane s) = true) (l : L) :
    select b i q (activeLane s) ≤ select b i q l := by
  have agent : b (activeLane s) = true ∧ (∃ k : S, activeLane s = activeLane k) :=
    ⟨gap,s,rfl⟩
  rw [select,ite_eq_left agent]
  by_cases prior : ∃ k, b k ≠ true
  · rw [ite_eq_left prior]
    exact Nat.zero_le _
  rw [ite_eq_right prior,select]
  split
  · exact Nat.le_refl _
  have all := firstBound i q (List.finRange 32)
  exact Nat.le_min.mpr ⟨all.1,all.2 l (List.mem_finRange l)⟩

variable {a : Input} {u : Run a} {d : D} {i : Nat}

def valueAt (u : Run a) (d : D) (i : Nat) (b : L → Bool) (q : L → Nat) (l : L) :=
  (Word.retired d 7).value (u.cut (select b i q l))

theorem atZero (site : u.site i = .scan d)
    (ret : ((u.state i).ports d 7).retired = true) (l : L)
    (ask : AtRead u i (.retired d 7) l) :
    u.values i (.retired d 7) l = 0 ↔ (u.offer i).sample l = some 0 := by
  have high : (Word.retired d 7).value (u.cut i) = 1 := by
    change ((u.state i).ports d 7).retired.toNat = 1
    rw [ret]; rfl
  rw [Q1.Progress.Evening.Interval.value ask,site,high]
  cases (u.offer i).sample l with
  | none => simp [Q1.Progress.Evening.Interval.clip,Q1.Progress.Evening.Interval.floorAt]
  | some x =>
    cases x <;> simp [Q1.Progress.Evening.Interval.clip,Q1.Progress.Evening.Interval.floorAt]

theorem fills (cold : u.state 0 = World.initial a) (b : L → Bool) (q : L → Nat)
    (site : u.site i = .scan d) (ret : ((u.state i).ports d 7).retired = true)
    (ask : ∀ l, AtRead u i (.retired d 7) l)
    (bind : ∀ l, u.values i (.retired d 7) l = valueAt u d i b q l)
    (hit : ∃ l, b l ≠ true ∨ (u.offer i).sample l = some 0)
    (s : S) (gap : b (activeLane s) = true) :
    (u.offer i).sample (activeLane s) = some 0 := by
  apply (atZero site ret _ (ask _)).mp
  rw [bind]
  obtain ⟨l,old | now⟩ := hit
  · have z : select b i q (activeLane s) = 0 := by
      rw [select,ite_eq_left ⟨gap,s,rfl⟩,ite_eq_left ⟨l,old⟩]
    rw [valueAt,z,Run.cut,cold,Q1.Progress.Evening.Interval.zero]
  have low := monotone u (Word.retired d 7) (earlier b i q s gap l)
  have zero := (bind l).symm.trans ((atZero site ret _ (ask l)).mpr now)
  exact Nat.eq_zero_of_le_zero (Nat.le_trans low (Nat.le_of_eq zero))

#assert_proof_axioms firstBound
#assert_proof_axioms past
#assert_proof_axioms earlier
#assert_proof_axioms atZero
#assert_proof_axioms fills
#print axioms fills

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ProbeClock
