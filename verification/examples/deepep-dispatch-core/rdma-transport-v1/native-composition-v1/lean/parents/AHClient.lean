import SameHistory

/-! Select a ticket by its absolute ordinal on an actual completed prefix.
This client also works with a completion time supplied by a different
scheduler, with no change to that schedule or input. -/
namespace Q1.Progress.CreditBridge
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open Extra.Fifo

variable {a : Input} (u : Run a) (d : D) (s : S) {i n t q j : Nat}

theorem markBefore (init : u.state 0 = World.initial a)
    (mem : covered (u.state n) d s j) : ∃ i, i < n ∧ Mark u d s i j := by
  induction n with
  | zero =>
    rw [init] at mem
    simp [covered,World.initial,DeepEPWindow32.State.covers] at mem
  | succ n ih =>
    by_cases old : covered (u.state n) d s j
    · obtain ⟨i,lt,h⟩ := ih old; exact ⟨i,by omega,h⟩
    · exact ⟨n,Nat.lt_succ_self n,old,mem⟩

theorem markUnique (one : Mark u d s i j) (two : Mark u d s n j) : i = n := by
  rcases Nat.lt_trichotomy i n with lt | eq | gt
  · exact (two.1 (coveredMono u d s lt one.2)).elim
  · exact eq
  · exact (one.1 (coveredMono u d s gt two.2)).elim

structure Wrap (j q n : Nat) : Prop where
  ticket : j < a.total d s
  audit : ∃ i, i < n ∧ Installed u d s i j ∧
    (∀ k, Mark u d s k j → k = i) ∧
    ∃ t p, p < i ∧ a.ticket d s t = j ∧ u.site i = .mark s t d ∧
      Authority u d s t p q

theorem wrapped (init : u.state 0 = World.initial a) (done : Complete a (u.cut n))
    (valid : j < a.total d s) (old : q < j) (same : q % 4 = j % 4) :
    Wrap u d s j q n := by
  have endAt : (u.state n).ready d s = a.total d s := (done.links d s).1
  have ready : covered (u.state n) d s j := .inl (Nat.lt_of_lt_of_eq valid endAt.symm)
  obtain ⟨i,lt,mark⟩ := markBefore u d s init ready
  have paidFor := (safe u init n).marking i lt d s j mark
  obtain ⟨t,l,p,early,prior,_,eq,_,_,_,_,_,site,_,all⟩ := paidFor.joined
  exact ⟨valid,i,lt,paidFor,fun _ h => markUnique u d s h mark,
    t,p,Nat.lt_trans early prior,eq,site,all q old same⟩

theorem atProbe (a : Input) (fuel : Nat) :
    let x := World.initial a
    let p := Evaluate.probe a x fuel
    let z := roundRun (show World.Reach a x from .initial)
    p.world = z.state p.attempts ∧ HistorySafe z p.attempts ∧
      (p.done a = true → ∀ d s j q, j < a.total d s → q < j → q % 4 = j % 4 →
        Wrap z d s j q p.attempts) := by
  intro x p z
  have init : z.state 0 = World.initial a := rfl
  have eq : p.world = z.state p.attempts := (Evaluate.probe_eq (a := a) .initial fuel).2.1
  refine ⟨eq,safe z init _,?_⟩
  intro h d s j q valid old same
  have complete := (p.done_iff a).mp h
  rw [eq] at complete
  exact wrapped z d s init complete valid old same

namespace Trial

/-- The five-ticket mask from B's appendix trial, here given as one
launch so that the global channel and absolute token are explicit. -/
def five : Launch where
  length s := if s = 0 then 5 else 0
  cut _ := 5
  mask _ d _ := if d = 0 then 1 else 0

abbrev input := five.slice 0
abbrev actual := roundRun (show World.Reach input (World.initial input) from .initial)

theorem geometry :
    input.total 0 0 = 5 ∧ (∀ s, input.total 1 s = 0) ∧ input.total 0 1 = 0 ∧
    input.rows 0 0 = 5 ∧ (∀ r, r ≠ 0 → input.rows 0 r = 0) ∧
    (∀ d s, (five.slice 1).total d s = 0) ∧
    (input.cfg 0 0).routed 0 0 = true ∧ (input.cfg 0 7).routed 0 0 = false ∧
    input.ticket 0 0 4 = 4 := by decide +kernel

theorem single :
    ∃ n, Complete input (actual.cut n) ∧ HistorySafe actual n ∧ Wrap actual 0 0 4 0 n := by
  obtain ⟨n,done,_⟩ := actual.actualFinish rfl (fairFrom .initial)
  exact ⟨n,done,safe actual rfl n,
    wrapped actual 0 0 rfl done (by rw [geometry.1]; decide) (by decide) (by decide)⟩

theorem paired :
    ∃ n, (Pair.client five).Finished n ∧
      (∀ c, HistorySafe ((Pair.client five).channel c) n) ∧
      Wrap ((Pair.client five).channel 0) 0 0 4 0 n := by
  obtain ⟨n,done⟩ := (Pair.runLaunch five).2
  exact ⟨n,done,traceSafe _ rfl n,wrapped _ 0 0 rfl (done.complete 0)
    (by change 4 < input.total 0 0; rw [geometry.1]; decide) (by decide) (by decide)⟩

end Trial

#assert_proof_axioms wrapped
#assert_proof_axioms atProbe
#assert_proof_axioms Trial.single
#assert_proof_axioms Trial.paired
end Q1.Progress.CreditBridge
