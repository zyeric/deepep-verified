import VSteps

/-! Bounded search, residual classes, and exact loss indices. A later
fresh decision may recover after a non-current observation. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {a : Input} {u v : Run a} {m : Mode} {d c : D} {n i j : Nat}

theorem historyWindow (b p) : Window .history b p ↔ phase b ≤ 14 := by
  constructor
  · rintro ⟨r,le,_⟩
    omega
  · exact fun h => ⟨7,h,.inl rfl⟩

theorem historyTest (u : Run a) (d n) :
    Viable .history u d n ↔ Reads u d n ∧
      (Compatible (board u d n) ∨ phase (board u d n) ≤ 14) := by
  unfold Viable Prepared Good
  rw [historyWindow,aligned_iff]

theorem freshTest (u : Run a) (d n) :
    Viable .fresh u d n ↔ Reads u d n ∧
      (Compatible (board u d n) ∨
       ∃ r : R, phase (board u d n) ≤ 2 * r.val ∧ ((u.state n).ports d r).retired = false) := by
  simp [Viable,Prepared,Good,aligned_iff,Window,CanRead,board]

theorem weaken (h : Viable .fresh u d n) : Viable .history u d n := by
  obtain ⟨ok,ready⟩ := (freshTest _ _ _).mp h
  apply (historyTest _ _ _).mpr
  refine ⟨ok,?_⟩
  rcases ready with done | ⟨r,le,_⟩
  · exact .inl done
  · exact .inr (by omega)

theorem historyClosed (init : u.state 0 = World.initial a) (le : i ≤ j)
    (h : Viable .history u d j) : Viable .history u d i :=
  backward init le (by intro bad; contradiction) h

theorem freshClosed (init : u.state 0 = World.initial a) (le : i ≤ j)
    (latest : ∀ t, i ≤ t → t < j → Now u t)
    (h : Viable .fresh u d j) : Viable .fresh u d i :=
  backward init le (fun _ => latest) h

/-- Four verdicts classify replay, fresh feasibility, and general feasibility.
This is a decision quotient, not a bisimulation of future machine behavior. -/
inductive Class where
  | inexact
  | trapped
  | needsOld
  | fresh
  deriving DecidableEq, Repr

def classify (u : Run a) (d : D) (n : Nat) : Class :=
  if Viable .fresh u d n then .fresh
  else if Viable .history u d n then .needsOld
  else if CheckPrefix u d n then .trapped
  else .inexact

theorem classes (u : Run a) (d n) :
    (classify u d n = .fresh ↔ Viable .fresh u d n) ∧
    (classify u d n = .needsOld ↔ Viable .history u d n ∧ ¬ Viable .fresh u d n) ∧
    (classify u d n = .trapped ↔ Reads u d n ∧ ¬ Viable .history u d n) ∧
    (classify u d n = .inexact ↔ ¬ Reads u d n) := by
  unfold classify
  by_cases fresh : Viable .fresh u d n
  · simp [fresh,weaken fresh,fresh.1]
  by_cases general : Viable .history u d n
  · simp [fresh,general,general.1]
  by_cases prefixOk : CheckPrefix u d n
  · simp [fresh,general,prefixOk,(checkPrefix_iff _ _ _).mp prefixOk]
  · have bad : ¬ Reads u d n := fun ok => prefixOk ((checkPrefix_iff _ _ _).mpr ok)
    simp [fresh,general,prefixOk,bad]

/-- First negative decision in a bounded prefix. Never assumes monotonicity. -/
def firstLost (m : Mode) (u : Run a) (d : D) : Nat → Option Nat
  | 0 => if Viable m u d 0 then none else some 0
  | j+1 => match firstLost m u d j with
    | some k => some k
    | none => if Viable m u d (j+1) then none else some (j+1)

def First (m : Mode) (u : Run a) (d : D) (k : Nat) :=
  ¬ Viable m u d k ∧ ∀ t, t < k → Viable m u d t

theorem firstSpec (m) (u : Run a) (d n) :
    match firstLost m u d n with
    | none => ∀ i, i ≤ n → Viable m u d i
    | some k => k ≤ n ∧ First m u d k := by
  induction n with
  | zero =>
    rw [firstLost]
    by_cases valid : Viable m u d 0 <;> simp only [valid,↓reduceIte]
    · intro i hi
      have e : i = 0 := by omega
      subst i
      assumption
    · exact ⟨Nat.le_refl _,by assumption,fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    rw [firstLost]
    cases eq : firstLost m u d n <;> rw [eq] at ih
    · simp only
      by_cases valid : Viable m u d (n+1) <;> simp only [valid,↓reduceIte]
      · intro i hi
        by_cases e : i = n+1
        · subst i; assumption
        exact ih i (by omega)
      · exact ⟨Nat.le_refl _,by assumption,fun i hi => ih i (by omega)⟩
    · exact ⟨Nat.le_succ_of_le ih.1,ih.2⟩

#assert_proof_axioms historyTest
#assert_proof_axioms freshTest
#assert_proof_axioms historyClosed
#assert_proof_axioms classes
#assert_proof_axioms firstSpec
end Q1.Progress.Viability
