import BFourLines

/-! If a client has already segmented its F2 prefixes by native step,
keep even those internal boundaries, including all empty segments. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
variable {a : Input} {u v : Run a} {c d : D} {n : Nat}

structure Partial (u : Run a) (c d : D) (n : Nat) where
  point : ∀ i, i ≤ n → Lift.Point u c d i
  initial : (point 0 (Nat.zero_le _)).atCut = Lift.cold a c d ∧
    (point 0 (Nat.zero_le _)).frames = []
  links : ∀ i h, Lift.Follows (point i (Nat.le_of_lt h)) (point (i+1) h)

def copy (e : Lift.Same u v n) (x : Lift.Point u c d n) : Lift.Point v c d n :=
  ⟨x.atCut,x.frames,x.paired.transfer e⟩

def Partial.splice (h : Partial u c d n) (e : Lift.Same u v n) (s : Lift.Stream v c d)
    (i : Nat) : Lift.Point v c d i :=
  if le : i ≤ n then copy (e.restrict le) (h.point i le) else s.point i

theorem Partial.before (h : Partial u c d n) (e : Lift.Same u v n) (s : Lift.Stream v c d)
    {i} (le : i ≤ n) : h.splice e s i = copy (e.restrict le) (h.point i le) := by
  rw [splice,dite_eq_left le]

theorem Partial.beyond (h : Partial u c d n) (e : Lift.Same u v n) (s : Lift.Stream v c d)
    (agree : s.point n = copy e (h.point n (Nat.le_refl _))) {i} (ge : n ≤ i) :
    h.splice e s i = s.point i := by
  rcases Nat.eq_or_lt_of_le ge with eq|lt
  · subst i
    rw [h.before e s (Nat.le_refl _),agree]
  · rw [splice,dite_eq_right (Nat.not_le_of_gt lt)]

theorem Partial.extend (h : Partial u c d n) (e : Lift.Same u v n) (ok : ∀ i, Lift.ReadAt v d i) :
    ∃ s : Lift.Stream v c d, ∀ i le, s.point i = copy (e.restrict le) (h.point i le) := by
  let x := copy e (h.point n (Nat.le_refl _))
  obtain ⟨s,agree⟩ := Anchor.connect x.paired (Anchor.next x ok)
    (Anchor.linked x ok) (Anchor.first x ok)
  have edge : s.point n = x := (agree n (Nat.le_refl _)).trans (Anchor.first x ok)
  have init : (h.splice e s 0).atCut = Lift.cold a c d ∧ (h.splice e s 0).frames = [] := by
    rw [h.before e s (Nat.zero_le _)]
    exact h.initial
  have next (i) : Lift.Follows (h.splice e s i) (h.splice e s (i+1)) := by
    by_cases lt : i < n
    · rw [h.before e s (Nat.le_of_lt lt),h.before e s lt]
      obtain ⟨rest,eq,steps,labels⟩ := h.links i lt
      exact ⟨rest,eq,steps,fun b => (labels b).trans (e.labels lt d b)⟩
    · rw [h.beyond e s edge (Nat.le_of_not_gt lt),h.beyond e s edge (by omega)]
      exact s.follows i
  exact ⟨⟨h.splice e s,init,next⟩,fun _ le => h.before e s le⟩

#assert_proof_axioms Partial.before
#assert_proof_axioms Partial.beyond
#assert_proof_axioms Partial.extend
end Q1.Progress.Native.Joint.Mapping
