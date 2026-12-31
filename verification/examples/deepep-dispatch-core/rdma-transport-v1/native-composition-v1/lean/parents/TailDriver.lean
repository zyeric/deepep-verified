import ProgressRouted

/-! Supplemental clients of the frozen B interface. No changes to the
instance model or to the toolchain replay root. -/
namespace Q1.Progress.Extra
variable {a : Input} (u : Run a) (n : Nat)

def schedule (i : Nat) : Attempt :=
  if i < n then u.offer i else fresh (cycle (roster a) .idle i)

/-- Preserve all earlier attempts, including failed and stale attempts.
Then use the input-derived cyclic roster without consulting the state. -/
def resume : Run a := driveRun u.origin (schedule u n)

theorem before (i : Nat) (hi : i ≤ n) :
    (resume u n).state i = u.state i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have offer : (resume u n).offer i = u.offer i := ite_eq_left (show i < n from hi)
    rw [(resume u n).next,u.next i]
    simp only [Run.values,Run.site,offer,ih (by omega)]

theorem fair : (resume u n).Fair := by
  let v := resume u n
  have freshFrom (i : Nat) (hi : n ≤ i) : v.offer i = fresh (cycle (roster a) .idle i) :=
    ite_eq_right (Nat.not_lt_of_ge hi)
  have kind (w) : v.FairKind w := by
    intro k _ i on
    have member := listed (on i (Nat.le_refl _))
    obtain ⟨j,hj,atJ⟩ := repeats .idle member (max n i)
    refine ⟨j,by omega,?_⟩
    change (v.offer j).site = k
    rw [freshFrom j (by omega),atJ]
    rfl
  refine ⟨kind _,?_,kind _,kind _⟩
  intro w l _
  refine ⟨n,fun i hi _ => ?_⟩
  change v.values i w l = _
  unfold Run.values
  rw [freshFrom i hi]
  exact World.latestLane _ _ _ _ _ rfl

/-- Arbitrary finite delays remain possible even if all later samples
are exact and every site gets its turn. Applies to nonempty instances. -/
theorem noBound (a : Input) (limit : Nat) :
    ∃ v : Run a, v.state 0 = World.initial a ∧ v.Fair ∧
      (∀ i, i ≤ limit → v.state i = World.initial a ∧ ¬ Complete a (v.cut i)) ∧
      ∃ j, limit < j ∧ Complete a (v.cut j) ∧ (∀ d r, v.Account d r j) ∧
        CommVerify.replay (World.tick a) ((List.range j).map v.offer) (World.initial a) =
          some (v.state j) := by
  let delay := driveRun (a := a) .initial (fun _ => fresh .idle)
  let v := resume delay limit
  have frozen (i) : delay.state i = World.initial a := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have stay := idle a (delay.state i) (delay.offer i) rfl
      exact (Option.some.inj ((delay.step i).symm.trans stay)).trans ih
  have early (i) (hi : i ≤ limit) :
      v.state i = World.initial a ∧ ¬ Complete a (v.cut i) := by
    have eq : v.state i = World.initial a := (before delay limit i hi).trans (frozen i)
    refine ⟨eq,fun h => ?_⟩
    have done := h.exited 0
    rw [Run.cut,eq] at done
    exact Bool.false_ne_true done
  have f : v.Fair := fair delay limit
  obtain ⟨j,done,events,replay,_⟩ := v.actualFinish rfl f
  exact ⟨v,rfl,f,early,j,Nat.lt_of_not_ge (fun le => (early j le).2 done),done,events,replay⟩

#assert_proof_axioms fair
#assert_proof_axioms before
#assert_proof_axioms noBound
end Q1.Progress.Extra
