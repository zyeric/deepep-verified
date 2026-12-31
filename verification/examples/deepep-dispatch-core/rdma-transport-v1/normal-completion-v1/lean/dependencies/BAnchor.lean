import BFeasible

/-! Extend a caller's already chosen F2 history. The supplied events,
frames and the cut state remain fixed. The only forward step here is
the imported Point.advance. -/
namespace Q1.Progress.Native.Joint.Mapping.Anchor
open CreditBridge
open CreditBridge.Lift (P Point Follows Segment Coupled Stream ReadAt)
variable {a : Input} {u : Run a} {c d : D} {n : Nat}
  {t : P} {fs : List Lift.Global}

abbrev Future (u : Run a) (c d : D) (n : Nat) :=
  (i : Nat) → n ≤ i → Point u c d i

def Linked (f : Future u c d n) :=
  ∀ i h, Follows (f i h) (f (i+1) (Nat.le_succ_of_le h))

noncomputable def next (x : Point u c d n) (ok : ∀ i, ReadAt u d i) :
    Future u c d n
  | 0,le => (show n = 0 by omega) ▸ x
  | i+1,le =>
    if h : n ≤ i then ((next x ok i h).advance (ok i)).choose
    else (show n = i+1 by omega) ▸ x

theorem first (x : Point u c d n) (ok : ∀ i, ReadAt u d i) :
    next x ok n (Nat.le_refl _) = x := by
  cases n with
  | zero => rfl
  | succ k => simp only [next,dite_eq_right (Nat.not_succ_le_self _)]

theorem linked (x : Point u c d n) (ok : ∀ i, ReadAt u d i) : Linked (next x ok) := by
  intro i h
  simp only [next,dite_eq_left h]
  exact ((next x ok i h).advance (ok i)).choose_spec

def prepend (x : Point u c d n) (f : Future u c d (n+1)) : Future u c d n :=
  fun i le => if h : n = i then h ▸ x else f i (by omega)

theorem add (x : Point u c d n) (f : Future u c d (n+1)) (link : Linked f)
    (glue : Follows x (f (n+1) (Nat.le_refl _))) : Linked (prepend x f) := by
  intro i le
  by_cases eq : n = i
  · subst i
    simp only [prepend,dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _))]
    exact glue
  · have far : n ≠ i+1 := by omega
    simp only [prepend,dite_eq_right eq,dite_eq_right far]
    exact link i (by omega)

theorem connect (path : Coupled u c d n t fs) (f : Future u c d n) (link : Linked f)
    (start : f n (Nat.le_refl _) = ⟨t,fs,path⟩) :
    ∃ s : Stream u c d, ∀ i h, s.point i = f i h := by
  induction path with
  | initial init =>
    have firstEq := start
    exact ⟨⟨fun i => f i (Nat.zero_le _),by rw [firstEq]; exact ⟨rfl,rfl⟩,fun i => link i (Nat.zero_le _)⟩,fun _ _ => rfl⟩
  | @more i p e y xs old path _ exactAt ih =>
    let x : Point u c d i := ⟨p,e,old⟩
    have glue : Follows x (f (i+1) (Nat.le_refl _)) := by
      rw [start]
      exact ⟨xs,rfl,path,exactAt⟩
    obtain ⟨s,every⟩ := ih (prepend x f) (add x f link glue)
      (by simp only [prepend]; exact rfl)
    refine ⟨s,fun j ge => ?_⟩
    rw [every j (by omega),prepend,dite_eq_right (show i ≠ j by omega)]

theorem through (path : Coupled u c d n t fs) (ok : ∀ i, ReadAt u d i) :
    ∃ s : Stream u c d, (s.point n).atCut = t ∧ (s.point n).frames = fs := by
  let x : Point u c d n := ⟨t,fs,path⟩
  obtain ⟨s,h⟩ := connect path (next x ok) (linked x ok) (first x ok)
  exact ⟨s,by rw [h n (Nat.le_refl _),first]; exact ⟨rfl,rfl⟩⟩

#assert_proof_axioms first
#assert_proof_axioms linked
#assert_proof_axioms add
#assert_proof_axioms connect
#assert_proof_axioms through
end Q1.Progress.Native.Joint.Mapping.Anchor
