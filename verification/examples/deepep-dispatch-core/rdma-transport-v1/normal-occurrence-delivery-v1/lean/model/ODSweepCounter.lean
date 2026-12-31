import ODSweepPhase
import ODGrantOwner

/-! The supplied worker mapping exposes an exact counter. This argument
works on any cold Crew.Follows trace, before imposing any read policy.
It depends on the single scan cell and the initialized, unwrapped PC. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep
open Q1.OccurrenceDelivery.SourceCall.Retry
open Viability (phase)
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

abbrev coord (c d : D) : Crew.Actor := (c,.forwardCoord d)
abbrev count (g : Crew.Dispatch) (c d : D) (i : Nat) := Crew.pc g (coord c d) i

variable {B : Launch} {v : Pair.Trace B} {g : Crew.Dispatch} {c d : D} {i : Nat}

theorem cell (g : Crew.Dispatch) (c d : D) (i : Nat) :
    Crew.slot g (coord c d) i = .instruction (.scan d) := by
  have hz : Crew.pc g (c,.forwardCoord d) i % 1 = 0 := by omega
  simp [coord,Crew.slot,Crew.phases,cycle,hz]

theorem granted (steps : Crew.Follows v g) (site : (v.channel c).site i = .scan d) :
    g i = some (coord c d) := by
  change ((v.offer i).atChannel c).site = .scan d at site
  by_cases home : (v.offer i).channel = c
  · rw [Choice.atChannel,ite_eq_left home] at site
    exact Crew.Grant.granted (i := i) (c := c) (k := .scan d) steps (by intro h; cases h)
      ⟨home,site⟩
  simp [Choice.atChannel,home,fresh] at site

theorem selected (steps : Crew.Follows v g) (live : ((v.state i c).scan d).exited = false)
    (grant : g i = some (coord c d)) : (v.channel c).site i = .scan d := by
  have wait : (v.state i c).waiting (B.slice c) (.scan d) := live
  have result : Crew.resolve (B.slice c) (v.state i c) (.instruction (.scan d)) = .scan d :=
    Crew.current ((v.channel c).sound i) wait rfl
  have hit : ((v.offer i).channel,(v.offer i).offer.site) = (c,Site.scan d) := by
    rw [steps i,Crew.select,grant]
    change (c,Crew.resolve (B.slice c) (v.state i c) (Crew.slot g (coord c d) i)) = _
    rw [cell,result]
  have home : (v.offer i).channel = c := congrArg Prod.fst hit
  change ((v.offer i).atChannel c).site = _
  rw [Choice.atChannel,ite_eq_left home]
  exact congrArg Prod.snd hit

theorem countsUntil (init : v.state 0 = Pair.initial B) (steps : Crew.Follows v g)
    (early : ¬ Passed (v.channel c) d i) :
    count g c d i = phase (((v.channel c).state i).scan d) := by
  have cold : (v.channel c).state 0 = World.initial (B.slice c) := congrFun init c
  induction i with
  | zero => rw [cold]; rfl
  | succ i ih =>
    have prior : ¬ Passed (v.channel c) d i := fun h => early (passed_next.mpr (.inl h))
    have same := ih prior
    obtain ⟨live,small⟩ := before cold prior
    by_cases grant : g i = some (coord c d)
    · have site := selected (c := c) (d := d) steps live grant
      rw [count,Crew.pc,ite_eq_left grant,scanning site,
        (Viability.phase_next live (Viability.phase_lt (r := 7) small) _ _).1]
      exact congrArg Nat.succ same
    have off : (v.channel c).site i ≠ .scan d := fun site => grant (granted (c := c) steps site)
    rw [count,Crew.pc,ite_eq_right grant,frame off]
    exact same

theorem geAfter (init : v.state 0 = Pair.initial B) (steps : Crew.Follows v g)
    (old : Passed (v.channel c) d i) : 15 ≤ count g c d i := by
  induction i with
  | zero => obtain ⟨j,lt,_⟩ := old; exact False.elim (Nat.not_lt_zero j lt)
  | succ i ih =>
    by_cases prior : Passed (v.channel c) d i
    · have enough := ih prior
      rw [count,Crew.pc]
      split
      · exact Nat.le_succ_of_le enough
      exact enough
    have probe := (passed_next.mp old).resolve_left prior
    have grant := granted (c := c) steps probe.1
    have here : count g c d i = 14 :=
      (countsUntil (c := c) init steps prior).trans (phaseAt probe.2)
    rw [count,Crew.pc,ite_eq_left grant]
    change 15 ≤ count g c d i + 1
    rw [here]
    decide

theorem passed_iff (init : v.state 0 = Pair.initial B) (steps : Crew.Follows v g)
    (c d : D) (i : Nat) : Passed (v.channel c) d i ↔ 15 ≤ count g c d i := by
  refine ⟨geAfter (c := c) init steps,?_⟩
  intro lower
  apply Classical.byContradiction
  intro early
  have cold : (v.channel c).state 0 = World.initial (B.slice c) := congrFun init c
  rw [countsUntil (c := c) init steps early] at lower
  exact (by decide : ¬ (15 ≤ 14)) (Nat.le_trans lower (before cold early).2)

/-- Index 14 means the 15th grant is about to execute. No assumption
is made that any particular worker is ever granted. -/
theorem first_iff (init : v.state 0 = Pair.initial B) (steps : Crew.Follows v g)
    (c d : D) (i : Nat) :
    ¬ Passed (v.channel c) d i ∧ Hit (v.channel c) d i ↔
      count g c d i = 14 ∧ g i = some (coord c d) := by
  constructor
  · rintro ⟨early,hit⟩
    exact ⟨(countsUntil (c := c) init steps early).trans (phaseAt hit.2),
      granted (c := c) steps hit.1⟩
  rintro ⟨here,given⟩
  have early : ¬ Passed (v.channel c) d i := by
    rw [passed_iff init steps,here]
    decide
  have cold : (v.channel c).state 0 = World.initial (B.slice c) := congrFun init c
  have live := (before cold early).1
  have full : phase (((v.channel c).state i).scan d) = 2 * (7 : R).val :=
    (countsUntil (c := c) init steps early).symm.trans here
  obtain ⟨cur,off⟩ := Viability.phase_here full
  exact ⟨early,selected steps live given,row_of_probe live off cur⟩

#assert_proof_axioms cell
#assert_proof_axioms granted
#assert_proof_axioms selected
#assert_proof_axioms countsUntil
#assert_proof_axioms geAfter
#assert_proof_axioms passed_iff
#assert_proof_axioms first_iff
#print axioms passed_iff
#print axioms first_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep
