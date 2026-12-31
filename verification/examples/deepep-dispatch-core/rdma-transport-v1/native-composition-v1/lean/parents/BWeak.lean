import BCombined
import AppendixAudit

/-! Distinguish the premise of progress at a specific guard, the complete
set of sufficient responses, and retries with no conditional guarantee. -/
namespace Q1.Progress.Native
variable {b : Launch} {v : Pair.Trace b} {c : D}

theorem checkedAt (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b) (j : Nat) :
    At Checked v j := check (allChannels v cold j)

/-- Only the schedule and reads for k are postulated. Some work becomes
visible at j. The changed field need not belong to k. -/
theorem localResponse (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b)
    (c : D) (k : Work) (n : Nat)
    (scheduled : (v.channel c).Schedules k) (read : Extra.Local.Load (v.channel c) k)
    (ready : Ready (b.slice c) ((v.channel c).cut n) k) :
    ∃ j, n ≤ j ∧ (∀ i, n ≤ i → i ≤ j → (v.channel c).cut i = (v.channel c).cut n) ∧
      Effective v c j ∧ At Checked v j ∧ At Checked v (j+1) := by
  obtain ⟨m,lo,ne⟩ := Extra.Local.progress k n scheduled read ready
  obtain ⟨j,h,_,same,changed⟩ := boundary lo (Ne.symm ne)
  have picked : (v.offer j).channel = c := by
    apply Classical.byContradiction
    intro away
    exact changed (congrArg (fun x : World => x.cut (b.slice c)) (Pair.isolated (v.step j) c away))
  have step : Effective v c j :=
    ⟨picked,(v.channel c).mono j,changed,fun e h =>
      Pair.isolated (v.step j) e (fun eq => h (eq.symm.trans picked))⟩
  exact ⟨j,h,same,step,checkedAt v cold j,checkedAt v cold (j+1)⟩

theorem windowFair (v : Pair.Trace b) :
    (∀ c, Extra.Window.Fair (v.channel c)) ↔ v.Fair :=
  ⟨fun all c => (all c).original,fun fair c => Extra.Window.ofOriginal (fair c)⟩

theorem responses (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b)
    (services : ∀ c, Extra.Window.Fair (v.channel c)) : Solution Checked v :=
  verified v cold ((windowFair v).mp services)

/-- Each short column discharges exactly its own report obligation.
No condition on the length of any other column. -/
theorem mixed (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b)
    (base : ∀ c, Extra.Window.Base (v.channel c))
    (flags : ∀ c d r, Extra.VoteAt (v.channel c) d r)
    (reports : ∀ c d r s, 4 < (b.slice c).total d s → Extra.Window.Column (v.channel c) d r s) :
    Solution Checked v := by
  apply responses v cold
  intro c
  refine ⟨base c,flags c,fun d r s => ?_⟩
  by_cases short : (b.slice c).total d s ≤ 4
  · exact Extra.Window.short short
  · exact reports c d r s (by omega)

#assert_proof_axioms checkedAt
#assert_proof_axioms localResponse
#assert_proof_axioms windowFair
#assert_proof_axioms responses
#assert_proof_axioms mixed
end Q1.Progress.Native
