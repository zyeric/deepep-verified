import VLimits
import VSplit

/-! Uniform earliest losses over all native inputs, schedules and samples.
A blank active lane certifies retirement of every already probed reader.
For exact prefixes the first possible losses are thus 8 retirements
plus one, respectively fifteen, scanner probes. -/
namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane)
variable {a : Input} {u : Run a} {c d : D} {n : Nat}

theorem passed (b : Scanner) (p : Ports) {total : S → Nat} (sound : b.Sound p total)
    {s : S} (missing : blank b (activeLane s) = true) (r : R)
    (past : 2 * r.val < phase b) : (p r).retired = true := by
  obtain ⟨noneYet,skipped⟩ := (blank_iff _ _).mp missing
  by_cases behind : r.val < b.cursor
  · exact (sound.columns s).emptyScan noneYet r behind
  cases f : b.flags with
  | none => simp [phase,f] at past; omega
  | some bits =>
    simp [phase,f] at past
    have lo : b.cursor < 8 := by omega
    have eq : (⟨b.cursor,lo⟩ : R) = r := Fin.ext (by change b.cursor = r.val; omega)
    have was := sound.captured bits f lo _ (skipped bits f)
    rwa [eq] at was

/-- On actual native states the fresh test can omit the cursor:
an unretired reader has yet to be probed whenever an active lane is blank. -/
theorem freshSimple (u : Run a) (d n) :
    Viable .fresh u d n ↔ Reads u d n ∧
      (Compatible (board u d n) ∨ ∃ r, ((u.state n).ports d r).retired = false) := by
  rw [freshTest]
  apply and_congr_right
  intro _
  constructor
  · rintro (ok | ⟨r,_,live⟩)
    · exact .inl ok
    exact .inr ⟨r,live⟩
  rintro (ok | ⟨r,live⟩)
  · exact .inl ok
  by_cases le : phase (board u d n) ≤ 2 * r.val
  · exact .inr ⟨r,le,live⟩
  left
  apply (aligned_iff _).mp
  intro s absent
  have stopped := passed _ _ ((u.sound n).scan d) absent r (Nat.lt_of_not_ge le)
  rw [live] at stopped
  contradiction

def retiredCount (p : Ports) := (List.finRange 8).countP (fun r => (p r).retired)

theorem changeOne (p q : Ports) (r : R) (same : ∀ j, j ≠ r → q j = p j) :
    retiredCount q ≤ retiredCount p + 1 := by
  suffices ∀ xs : List R, xs.Nodup → xs.countP (fun j => (q j).retired) ≤
      xs.countP (fun j => (p j).retired) + 1 from this (List.finRange 8) (by decide)
  intro xs
  induction xs with
  | nil => simp
  | cons j js ih =>
    intro nd
    obtain ⟨out,unique⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons,List.countP_cons]
    by_cases hit : j = r
    · subst j
      have tail : js.countP (fun t => (q t).retired) = js.countP (fun t => (p t).retired) := by
        apply List.countP_congr
        intro t mem
        rw [same t (by intro eq; subst t; contradiction)]
      rw [tail]
      split <;> split <;> omega
    rw [same j hit]
    have := ih unique
    omega

theorem oneReader (u : Run a) (d i) :
    ∃ r, ∀ j : R, j ≠ r → (u.state (i+1)).ports d j = (u.state i).ports d j := by
  let r : R := match u.site i with
    | .run _ x | .waitCopy _ x | .receive _ x | .finishRead _ x => x
    | _ => 0
  refine ⟨r,?_⟩
  intro j ne
  have off : (u.site i).port (u.values i) d j = .rest := by
    unfold r at ne
    cases k : u.site i <;> simp [Site.port,k] at ne ⊢ <;>
      simp [Ne.symm ne]
  rw [u.next]
  simp only [World.ports,World.advance,off]
  rfl

theorem phaseUpper (b : Scanner) (p o) : phase (b.tick p o) ≤ phase b + 1 := by
  cases live : b.exited with
  | true => simp [Scanner.tick,live]
  | false =>
    by_cases lo : b.cursor < 8
    · exact Nat.le_of_eq (phase_next live lo p o).1
    cases e : b.empty <;> simp [Scanner.tick,lo,live,Scanner.finish,e,phase]

/-- The two pieces of work are disjoint even though Scanner steps
may leave the projected Cut unchanged. -/
theorem paidByTime (init : u.state 0 = World.initial a) (d n) :
    retiredCount ((u.state n).ports d) + phase (board u d n) ≤ n := by
  induction n with
  | zero =>
    unfold board
    rw [init]
    exact Nat.le_refl 0
  | succ i ih =>
    unfold board at *
    by_cases hit : u.site i = .scan d
    · rw [scanAt hit,scanPorts hit]
      have h := phaseUpper ((u.state i).scan d) ((u.state i).ports d) (scanRead (u.values i) d)
      omega
    rw [scanStable hit]
    obtain ⟨r,off⟩ := oneReader u d i
    have h := changeOne _ _ r off
    omega

theorem freshLoss (init : u.state 0 = World.initial a) (ok : Reads u d n)
    (lost : ¬Viable .fresh u d n) :
    0 < phase (board u d n) ∧ 8 + phase (board u d n) ≤ n ∧
      ∀ r, ((u.state n).ports d r).retired = true := by
  have bad : ¬Aligned (board u d n) := fun alg => lost ⟨ok,.inl alg⟩
  have all (r) : ((u.state n).ports d r).retired = true := by
    cases e : ((u.state n).ports d r).retired with
    | true => rfl
    | false => exact False.elim (lost ((freshSimple _ _ _).mpr ⟨ok,.inr ⟨r,e⟩⟩))
  have spent := paidByTime init d n
  have len : retiredCount ((u.state n).ports d) = 8 := by simp [retiredCount,all]
  rw [len] at spent
  exact ⟨Nat.pos_of_ne_zero (fun eq => bad (zeroPhase init d n eq)),spent,all⟩

theorem earliest (init : u.state 0 = World.initial a) (ok : Exact u c d n) :
    (¬ CanFinish .fresh u c d n → 9 ≤ n) ∧
    (¬ CanFinish .history u c d n → 23 ≤ n) := by
  rw [←viable_iff init .fresh c d n,←viable_iff init .history c d n]
  have pre := (iffReads u init c d n).mp ok
  constructor
  · intro lost
    obtain ⟨pos,le,_⟩ := freshLoss init pre lost
    omega
  · intro lost
    obtain ⟨_,le,_⟩ := freshLoss init pre (fun h => lost (weaken h))
    have late : 14 < phase (board u d n) := Nat.lt_of_not_ge
      (fun h => lost ((historyTest _ _ _).mpr ⟨pre,.inr h⟩))
    omega

theorem earliestSharp (c : D) :
    Exact SplitVote.run c 0 9 ∧ ¬ CanFinish .fresh SplitVote.run c 0 9 ∧
    Exact SplitVote.run c 0 23 ∧ ¬ CanFinish .history SplitVote.run c 0 23 := by
  rw [(Split.sharp c 9).1,(Split.sharp c 9).2.1,(Split.sharp c 23).1,(Split.sharp c 23).2.2]
  decide

#assert_proof_axioms freshSimple
#assert_proof_axioms paidByTime
#assert_proof_axioms earliest
#assert_proof_axioms earliestSharp
end Q1.Progress.Viability
