import ProgressAudit

/-! Residual feasibility of the in-flight 32-lane scan.
The pending flags already commit the next visit, even before its load. -/
namespace Q1.Progress.Viability
open N9.CoordinatorWindow.Projected (activeLane)
inductive Mode where
  | fresh
  | history
  deriving DecidableEq, Repr

/-- There are 16 probe steps, followed by close. -/
def phase (b : Scanner) := 2 * b.cursor + b.flags.isSome.toNat

/-- Blank after accounting for the outstanding visit, if any. -/
def blank (b : Scanner) (l : L) : Bool :=
  (b.sample l).isNone && (b.flags.map (fun f => f l)).getD true

def Aligned (b : Scanner) : Prop :=
  ∀ s : S, blank b (activeLane s) = true → ∀ l : L, blank b l = true

def CanRead (m : Mode) (p : Ports) (r : R) : Prop :=
  m = .history ∨ (p r).retired = false

/-- A visit whose retirement bits have *not* yet been read. -/
def Window (m : Mode) (b : Scanner) (p : Ports) : Prop :=
  ∃ r : R, phase b ≤ 2 * r.val ∧ CanRead m p r

def Good (m : Mode) (b : Scanner) (p : Ports) : Prop :=
  Aligned b ∨ Window m b p

instance (b : Scanner) : Decidable (Aligned b) := by unfold Aligned; infer_instance
instance (m p r) : Decidable (CanRead m p r) := by unfold CanRead; infer_instance
instance (m b p) : Decidable (Window m b p) := by unfold Window; infer_instance
instance (m b p) : Decidable (Good m b p) := by unfold Good; infer_instance

variable {b b' : Scanner} {p p' : Ports} {m : Mode} {r : R} {o : ScanRead}

theorem blank_iff (b : Scanner) (l : L) :
    blank b l = true ↔ b.sample l = none ∧ ∀ f, b.flags = some f → f l = true := by
  cases flag : b.flags <;> simp [blank,flag]

theorem whenEmpty (clear : b.empty = true) (off : b.flags = none) :
    Aligned b := by
  intro _ _ l
  exact (blank_iff b l).mpr ⟨(Scanner.empty_iff _).mp clear l,by simp [off]⟩

theorem alignedPast (same : ∀ l, blank b' l = blank b l) (ok : Aligned b') : Aligned b := by
  intro s hit l
  rw [←same] at hit ⊢
  exact ok s hit l

theorem blankVisit {f} (held : b.flags = some f) (p o r) (l : L) :
    blank (b.visit p o r f) l = blank b l := by
  cases h : f l <;> simp [blank,Scanner.visit,held,h]

theorem blankObserve (off : b.flags = none) (p o r)
    (skip : ∀ l, o.flag l r = true) (ret : (p r).retired = true) (l : L) :
    blank (b.observe p o r) l = blank b l := by
  simp [blank,Scanner.observe,skip,ret,off]

theorem newVote (b : Scanner) (p : Ports) (o : ScanRead) (r : R)
    (hit : ∀ l, (o.flag l r && (p r).retired) = false) :
    Aligned (b.observe p o r) := by
  intro s h
  simp [blank,Scanner.observe,hit] at h

theorem phase_lt (small : phase b ≤ 2 * r.val) : b.cursor < 8 := by
  unfold phase at small
  omega

theorem phase_here (eq : phase b = 2 * r.val) :
    b.cursor = r.val ∧ b.flags = none := by
  cases f : b.flags <;> simp [phase,f] at eq ⊢ <;> omega

theorem phase_next (live : b.exited = false) (lo : b.cursor < 8) (p o) :
    phase (b.tick p o) = phase b + 1 ∧ (b.tick p o).exited = false := by
  cases f : b.flags <;>
    simp [phase,Scanner.tick,live,lo,f,Scanner.observe,Scanner.visit] <;> omega

theorem windowPast (later : phase b ≤ phase b')
    (mono : ∀ j, (p j).retired = true → (p' j).retired = true)
    (win : Window m b' p') : Window m b p := by
  obtain ⟨j,le,ok⟩ := win
  refine ⟨j,Nat.le_trans later le,?_⟩
  rcases ok with old | live
  · exact Or.inl old
  right
  cases h : (p j).retired
  · rfl
  · rw [mono j h] at live; contradiction

def Votes (b : Scanner) : Prop :=
  ∀ s : S, b.sample (activeLane s) = none → b.empty = true

/-- One step of the backward implication. No assumptions on future service.
A failed test persists through arbitrary admissible observation choices. -/
theorem scanPast (bound : b.cursor ≤ 8) (possible : ∀ f, b.flags = some f → b.cursor < 8)
    (honest : m = .fresh → ∀ j, (p j).retired = true → ∀ l, o.flag l j = true)
    (legal : b.exited = false → b.cursor = 8 → Votes b)
    (ok : Good m (b.tick p o) p) : Good m b p := by
  cases live : b.exited with
  | true => simpa only [Scanner.tick,live,↓reduceIte] using ok
  | false =>
    by_cases lo : b.cursor < 8
    · let r : R := ⟨b.cursor,lo⟩
      rcases ok with all | win
      · cases held : b.flags with
        | some f =>
          simp only [Scanner.tick,live,Bool.false_eq_true,↓reduceIte,lo,held] at all
          exact .inl (alignedPast (blankVisit held p o r) all)
        | none =>
          by_cases can : CanRead m p r
          · exact .inr ⟨r,by simp [phase,r,held],can⟩
          have fresh : m = .fresh := by
            cases m with
            | fresh => rfl
            | history => exact False.elim (can (.inl rfl))
          have stopped : (p r).retired = true := by
            cases e : (p r).retired with
            | true => rfl
            | false => exact False.elim (can (.inr e))
          simp only [Scanner.tick,live,Bool.false_eq_true,↓reduceIte,lo,held] at all
          exact .inl (alignedPast (blankObserve held p o r (honest fresh r stopped) stopped) all)
      · have step := (phase_next live lo p o).1
        exact .inr (windowPast (by omega) (fun _ h => h) win)
    · have off : b.flags = none := by
        cases e : b.flags with
        | none => rfl
        | some f => exact False.elim (lo (possible _ e))
      left
      intro s h
      exact whenEmpty (legal live (by omega) s ((blank_iff _ _).mp h).1) off s h

theorem stoppedStep (possible : ∀ f, b.flags = some f → b.cursor < 8)
    (pre : b.exited = true → Aligned b) (p o)
    (endAt : (b.tick p o).exited = true) : Aligned (b.tick p o) := by
  cases live : b.exited with
  | true => simpa [Scanner.tick,live] using pre live
  | false =>
    by_cases lo : b.cursor < 8
    · have e := (phase_next live lo p o).2
      rw [e] at endAt
      contradiction
    have off : b.flags = none := by
      cases e : b.flags with
      | none => rfl
      | some f => exact False.elim (lo (possible _ e))
    cases empty : b.empty with
    | true =>
      simp only [Scanner.tick,live,Bool.false_eq_true,lo,↓reduceIte,Scanner.finish,empty]
      exact whenEmpty (b := {b with exited := true}) empty off
    | false => simp [Scanner.tick,live,lo,Scanner.finish,empty] at endAt

#assert_proof_axioms scanPast
#assert_proof_axioms phase_next
#assert_proof_axioms stoppedStep
end Q1.Progress.Viability
