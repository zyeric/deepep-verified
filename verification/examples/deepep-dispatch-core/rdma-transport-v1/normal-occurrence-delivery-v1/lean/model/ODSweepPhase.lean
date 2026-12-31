import ODClockTiming

/-! Before the first last-row probe, no previous scan can already have
read the same retirement word. Time counts all ticks, including other
sites, other channels and stutters. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep
open Q1.Progress.Evening (AtRead)
open Viability (phase)
set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

variable {a : Input} {u : Run a} {d : D} {r : R} {l : L} {i j t : Nat}

def Hit (u : Run a) (d : D) (i : Nat) : Prop :=
  u.site i = .scan d ∧ row ((u.state i).scan d) = some 7

def Passed (u : Run a) (d : D) (i : Nat) : Prop :=
  ∃ j, j < i ∧ Hit u d j

theorem passed_next : Passed u d (i+1) ↔ Passed u d i ∨ Hit u d i := by
  constructor
  · rintro ⟨j,lt,h⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | early
    · exact .inr h
    exact .inl ⟨j,early,h⟩
  rintro (⟨j,lt,h⟩ | h)
  · exact ⟨j,Nat.lt_succ_of_lt lt,h⟩
  exact ⟨i,Nat.lt_succ_self _,h⟩

theorem scanning (site : u.site i = .scan d) :
    (u.state (i+1)).scan d =
      ((u.state i).scan d).tick ((u.state i).ports d) (scanRead (u.values i) d) := by
  rw [u.next,site]
  simp only [World.advance,ite_true]

theorem frame (site : u.site i ≠ .scan d) :
    (u.state (i+1)).scan d = (u.state i).scan d := by
  rw [u.next]
  simp only [World.advance,ite_eq_right site]

private theorem decode {x : World} {k : Site} (hit : x.asks a l k = some (.retired d r)) :
    k = .scan d ∧ row (x.scan d) = some r := by
  cases k <;> simp only [World.asks] at hit
  all_goals try contradiction
  case scan e =>
    have live : (x.scan e).exited = false := by
      apply Bool.eq_false_iff.mpr
      intro stop
      simp [stop] at hit
    have room : (x.scan e).cursor < 8 := by
      apply Nat.lt_of_not_ge
      intro big
      simp [live,Nat.not_lt_of_ge big] at hit
    cases held : (x.scan e).flags with
    | none =>
      simp [live,room,held] at hit
      obtain ⟨rfl,rfl⟩ := hit
      simp [row,live,room,held]
    | some f =>
      cases bit : f l <;> simp [live,room,held,bit] at hit
  all_goals split at hit <;> (try split at hit) <;> simp at hit

theorem read (hit : AtRead u i (.retired d r) l) :
    u.site i = .scan d ∧ row ((u.state i).scan d) = some r :=
  decode hit

theorem phaseAt {b : Scanner} (atRow : row b = some r) : phase b = 2 * r.val := by
  obtain ⟨_,off,cursor⟩ := probe_of_row atRow
  simp [phase,off,cursor]

/-- While the bit is clear, the scanner is live and has not gone
beyond the unprobed last row. -/
theorem before (init : u.state 0 = World.initial a) (early : ¬ Passed u d i) :
    ((u.state i).scan d).exited = false ∧ phase ((u.state i).scan d) ≤ 14 := by
  induction i with
  | zero =>
    rw [init]
    exact ⟨rfl,Nat.zero_le _⟩
  | succ i ih =>
    have no := mt passed_next.mpr early
    obtain ⟨live,small⟩ := ih (fun h => no (.inl h))
    by_cases site : u.site i = .scan d
    · have short : phase ((u.state i).scan d) < 14 := by
        apply Nat.lt_of_le_of_ne small
        intro eq
        have full : phase ((u.state i).scan d) = 2 * (7 : R).val := eq
        obtain ⟨cur,off⟩ := Viability.phase_here full
        exact no (.inr ⟨site,row_of_probe live off cur⟩)
      have bound : ((u.state i).scan d).cursor < 8 := Viability.phase_lt (r := 7) small
      rw [scanning site]
      obtain ⟨up,active⟩ := Viability.phase_next live bound ((u.state i).ports d)
        (scanRead (u.values i) d)
      exact ⟨active,by rw [up]; exact short⟩
    rw [frame site]
    exact ⟨live,small⟩

theorem later (init : u.state 0 = World.initial a) (early : ¬ Passed u d t)
    (lt : i < t) (hit : AtRead u i (.retired d r) l) :
    2 * r.val < phase ((u.state t).scan d) := by
  induction t with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ t ih =>
    have prior : ¬ Passed u d t := fun h => early (passed_next.mpr (.inl h))
    have active (site : u.site t = .scan d) :
        phase ((u.state (t+1)).scan d) = phase ((u.state t).scan d) + 1 := by
      obtain ⟨live,small⟩ := before init prior
      rw [scanning site]
      exact (Viability.phase_next live (Viability.phase_lt (r := 7) small) _ _).1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | less
    · obtain ⟨site,atRow⟩ := read hit
      rw [active site,phaseAt atRow]
      exact Nat.lt_succ_self _
    have up := ih prior less
    by_cases site : u.site t = .scan d
    · rw [active site]
      exact Nat.lt_succ_of_lt up
    rw [frame site]
    exact up

theorem priorPass (init : u.state 0 = World.initial a) (lt : i < t)
    (hit : AtRead u i (.retired d r) l) (again : row ((u.state t).scan d) = some r) :
    Passed u d t := by
  apply Classical.byContradiction
  intro early
  exact Nat.lt_irrefl _ ((phaseAt again) ▸ later init early lt hit : 2 * r.val < 2 * r.val)

#assert_proof_axioms passed_next
#assert_proof_axioms scanning
#assert_proof_axioms frame
#assert_proof_axioms read
#assert_proof_axioms phaseAt
#assert_proof_axioms before
#assert_proof_axioms later
#assert_proof_axioms priorPass
#print axioms priorPass
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep
