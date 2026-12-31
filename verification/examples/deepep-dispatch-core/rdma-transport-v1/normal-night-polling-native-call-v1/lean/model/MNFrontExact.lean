import MNFrontProgress

/-! An explicit realization, not a hardware progress guarantee.
Fix a finite blackout a0. A read afterwards services just the oldest
available change, if there is one. The controller uses current
outstanding versions and actual polling, not future per-tick samples. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
open Q1.Progress.Evening (AtRead)
open Q1.Progress.Evening.Interval (floorAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
variable {a : Input} {u : Run a} {w : Word} {l : L} {i j k : Nat} {f : Nat → Nat}
open scoped Classical

noncomputable def consume (u : Run a) (w : Word) (l : L) (a0 i j : Nat) : Nat :=
  if pending : a0 ≤ i ∧ AtRead u i w l ∧ w.value (u.cut j) < w.value (u.cut i)
  then Classical.choose (nextOfPending pending.2.2)
  else j

noncomputable def schedule (u : Run a) (w : Word) (l : L) (a0 : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => consume u w l a0 i (schedule u w l a0 i)

variable (u : Run a) (w : Word) (l : L) (a0 : Nat)
local notation "p" => schedule u w l a0

theorem discipline : Cursor u w l p := by
  refine ⟨rfl,?_⟩
  intro i
  rw [schedule,consume]
  split
  next pending =>
    exact Or.inr ⟨pending.2.1,Classical.choose_spec (nextOfPending pending.2.2)⟩
  next => exact Or.inl rfl

theorem service : Served u w l p := by
  intro often n debt
  obtain ⟨i,ge,ask⟩ := often (max n a0)
  have hi := Nat.le_trans (Nat.le_max_left _ _) ge
  have hit : a0 ≤ i ∧ AtRead u i w l ∧ w.value (u.cut ((p) i)) < w.value (u.cut i) :=
    ⟨Nat.le_trans (Nat.le_max_right _ _) ge,ask,debt i hi⟩
  refine ⟨i,hi,?_⟩
  rw [schedule,consume,dite_eq_left hit]
  exact (Classical.choose_spec (nextOfPending hit.2.2)).later

theorem waitZero (hi : i ≤ a0) : (p) i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [schedule,consume,dite_eq_right (fun h => Nat.not_le_of_gt hi h.1)]
    exact ih (Nat.le_of_succ_le hi)

theorem realize (cold : u.state 0 = World.initial a)
    (late : ∀ i, a0 ≤ i → AtRead u i w l → u.values i w l = w.value (u.cut i)) :
    Admits u w l p := by
  have h := discipline u w l a0
  apply (admits_iff h).mpr
  intro i ask
  by_cases ge : a0 ≤ i
  · rw [late i ge ask]
    exact Q1.Progress.Evening.monotone u w (h.past i)
  rw [waitZero u w l a0 (Nat.le_of_lt (Nat.lt_of_not_ge ge)),Run.cut,cold,Q1.Progress.Evening.Interval.zero]
  exact Nat.zero_le _

theorem queue_iff (cold : u.state 0 = World.initial a) :
    Queue u w l ↔ Eventually (fun i => AtRead u i w l → u.values i w l = w.value (u.cut i)) := by
  constructor
  · rintro ⟨_,h,fair,reads⟩
    apply converges h fair reads
    exact u.settles.of_eq (fun _ _ eq => congrArg (fun q => w.value q) eq)
  rintro ⟨n,eq⟩
  exact ⟨_,discipline u w l n,service u w l n,realize u w l n cold eq⟩

theorem visible_iff (cold : u.state 0 = World.initial a) :
    u.Visible ↔ ∀ w l, Queue u w l := by
  refine ⟨?_,visibility⟩
  intro h key lane
  apply (queue_iff u key lane cold).mpr
  exact h key lane (u.settles.of_eq (fun _ _ eq => congrArg (fun q => key.value q) eq))

#assert_proof_axioms discipline
#assert_proof_axioms service
#assert_proof_axioms waitZero
#assert_proof_axioms realize
#assert_proof_axioms queue_iff
#assert_proof_axioms visible_iff
#print axioms visible_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
