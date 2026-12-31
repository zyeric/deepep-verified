import VEarliest
import VReturn

/-! Local diagnostics for changes of verdict. History loss is irreversible.
If the new prefix is still exact, its first loss must be the row-7 flag,
not the visit or the closing vote. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {a : Input} {u : Run a} {i : Nat} {d : D}

theorem lastFlag {b : Scanner} {p : Ports} {o : ScanRead}
    (before : Good .history b p) (bad : ¬Good .history (b.tick p o) p)
    (stoppedOk : (b.tick p o).exited = true → Aligned (b.tick p o)) :
    phase b = 14 ∧ phase (b.tick p o) = 15 := by
  have incompatible : ¬ Aligned (b.tick p o) := fun ok => bad (.inl ok)
  have large : 14 < phase (b.tick p o) :=
    Nat.lt_of_not_ge (fun h => bad (.inr ((historyWindow _ _).mpr h)))
  cases live : b.exited with
  | true =>
    have eq : b.tick p o = b := by simp [Scanner.tick,live]
    rw [eq] at bad
    exact False.elim (bad before)
  | false =>
    by_cases lo : b.cursor < 8
    · have step := (phase_next live lo p o).1
      cases held : b.flags with
      | none =>
        have e : phase b = 2 * b.cursor := by simp [phase,held]
        omega
      | some f =>
        rcases before with aligned | win
        · have ok : Aligned (b.visit p o ⟨b.cursor,lo⟩ f) :=
            alignedPast (fun l => (blankVisit held p o ⟨b.cursor,lo⟩ l).symm) aligned
          simp only [Scanner.tick,live,Bool.false_eq_true,lo,↓reduceIte,held] at incompatible
          exact False.elim (incompatible ok)
        have small := (historyWindow _ _).mp win
        have e : phase b = 2 * b.cursor + 1 := by simp [phase,held]
        omega
    cases e : b.empty with
    | true =>
      exact False.elim (incompatible (stoppedOk (by simp [Scanner.tick,lo,live,Scanner.finish,e])))
    | false => simp [Scanner.tick,lo,live,Scanner.finish,e,phase] at large

def SplitAtLast (u : Run a) (d : D) (i : Nat) :=
  u.site i = .scan d ∧ phase (board u d i) = 14 ∧
  phase (board u d (i+1)) = 15 ∧ ¬Compatible (board u d (i+1))

theorem historyAlarm (init : u.state 0 = World.initial a) :
    First .history u d (i+1) ↔
      Viable .history u d i ∧ (¬ReadAt u d i ∨ SplitAtLast u d i) := by
  constructor
  · rintro ⟨lost,all⟩
    have before := all i (Nat.lt_succ_self i)
    refine ⟨before,?_⟩
    by_cases valid : ReadAt u d i
    · right
      have ok : Reads u d (i+1) := by
        intro j lt
        by_cases eq : j = i
        · subst j; exact valid
        exact before.1 j (by omega)
      have bad : ¬Prepared .history (u.state (i+1)) d := fun yes => lost ⟨ok,yes⟩
      have split : ¬ Compatible (board u d (i+1)) :=
        fun alg => bad (.inl ((aligned_iff _).mpr alg))
      have prev : Good .history (board u d i) ((u.state i).ports d) := before.2
      have stop := stopped init d (i+1)
      unfold Prepared Good at bad
      rw [historyWindow] at bad
      by_cases hit : u.site i = .scan d
      · refine ⟨hit,?_⟩
        unfold board at prev stop split ⊢
        rw [scanAt hit] at bad stop split ⊢
        have lostNext : ¬Good .history
            (((u.state i).scan d).tick ((u.state i).ports d) (scanRead (u.values i) d))
            ((u.state i).ports d) := by
          unfold Good
          rwa [historyWindow]
        have eq := lastFlag prev lostNext stop
        exact ⟨eq.1,eq.2,split⟩
      rw [scanStable hit] at bad
      unfold Good at prev
      rw [historyWindow] at prev
      exact False.elim (bad prev)
    exact .inl valid
  · rintro ⟨ok,why⟩
    refine ⟨?_,fun j lt => historyClosed init (by omega) ok⟩
    intro yes
    rcases why with step | ⟨_,_,p,no⟩
    · exact step (yes.1 i (Nat.lt_succ_self _))
    rcases ((historyTest _ _ _).mp yes).2 with fine | small
    · exact no fine
    omega

theorem recoveryNeedsOld (init : u.state 0 = World.initial a)
    (lost : ¬Viable .fresh u d i) (ok : Viable .fresh u d (i+1)) :
    OldFlag u d i := by
  apply Classical.byContradiction
  intro absent
  exact lost ⟨fun j lt => ok.1 j (by omega),
    noFlag init (ok.1 i (Nat.lt_succ_self _)) absent ok.2⟩

#assert_proof_axioms historyAlarm
#assert_proof_axioms recoveryNeedsOld
end Q1.Progress.Viability
