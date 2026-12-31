import SubmitVisibility

namespace Q1.Progress.Extra.Submit
open Cases

/-- The third and fourth dense tickets are ready too. Reading just two
suffices for the entire effect of the current submission. -/
def work := walk left (World.initial left)
  [.start 0 0,.mark 0 0 0,.mark 0 0 0,
   .start 0 2,.mark 0 2 0,.mark 0 2 0,
   .start 0 3,.mark 0 3 0,.mark 0 3 0,
   .start 0 4,.mark 0 4 0,.mark 0 4 0]

def ask (n : Nat) : Attempt := ⟨.submit 0 0,fun _ => some n⟩

theorem partialSample :
    World.Reach left work ∧ work.ready 0 0 = 4 ∧ (work.wire 0 0).sent = 0 ∧
    work.values left (ask 2) (.ready 0 0) 0 = 2 ∧
    World.tick left (ask 2) work = World.tick left (fresh (.submit 0 0)) work ∧
    (((work.advance left (.submit 0 0) (work.values left (ask 2))).wire 0 0).data = [2]) ∧
    (((work.advance left (.submit 0 0) (work.values left (ask 1))).wire 0 0).data = []) := by
  have reach : World.Reach left work := walk.reach .initial _
  refine ⟨reach,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  simp only [World.tick,fresh,World.latestValues]
  apply congrArg some
  apply sameSubmit (World.valid reach)
  unfold Enough
  decide +kernel

def stale := driveRun contention.1 (fun _ => ask 0)

theorem noGap (i : Nat) : stale.state i = filled := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have atSubmit : stale.site i = .submit 0 0 := rfl
    have sent : (filled.wire 0 0).sent = 2 := by decide +kernel
    have ready : filled.ready 0 0 = 2 := by decide +kernel
    have stationary (x : World) (v : Values) (bound : x.ready 0 0 ≤ (x.wire 0 0).sent) :
        x.advance left (.submit 0 0) v = x := by
      have noop (d s) :
          ((x.wire d s).attempt (left.total d s) (x.ready d s)
            ((Site.submit 0 0).wire v d s)) = x.wire d s := by
        by_cases both : (0 : D) = d ∧ (0 : S) = s
        · obtain ⟨rfl,rfl⟩ := both
          have h : ¬ (x.wire 0 0).sent < min (v (.ready 0 0) 0) (x.ready 0 0) := by omega
          simp [Site.wire,Wire.attempt,h]
        · simp [Site.wire,both,Wire.attempt]
      simp only [World.advance,Site.tx,Site.port,Tx.attempt,Endpoint.tick,reduceCtorEq,ite_false,noop]
      simp [Wire.credit]
    rw [stale.next i,atSubmit,ih]
    exact stationary _ _ (by omega)

/-- The value condition is strictly weaker on runs of the control
machine. This run omits transport, so it cannot refute fair termination. -/
theorem strict :
    Sufficient stale ∧ ¬ stale.Visible ∧ ¬ stale.FairKind .transport ∧
    ∀ i, (stale.state i).asks left 0 (stale.site i) = some (.ready 0 0) ∧
      stale.values i (.ready 0 0) 0 = 0 ∧ (stale.state i).ready 0 0 = 2 := by
  have ready : filled.ready 0 0 = 2 := by decide +kernel
  have sent : (filled.wire 0 0).sent = 2 := by decide +kernel
  have off (i) : (stale.state i).asks left 0 (stale.site i) = some (.ready 0 0) := by
    change (stale.state i).asks left 0 (.submit 0 0) = _
    rw [noGap]; decide +kernel
  refine ⟨⟨0,?_⟩,?_,?_,?_⟩
  · intro i _
    change Enough ((stale.state i).wire 0 0).sent ((stale.state i).ready 0 0) _
    rw [noGap]
    exact fun h => (Nat.lt_irrefl _ (show 2 < 2 by omega)).elim
  · intro vis
    obtain ⟨i,future⟩ := vis.fresh
    have eq := congrFun (congrFun (future i (Nat.le_refl _)) (.ready 0 0)) 0
    change (stale.state i).values left (ask 0) (.ready 0 0) 0 = (stale.state i).ready 0 0 at eq
    rw [noGap] at eq
    exact (by decide +kernel : filled.values left (ask 0) (.ready 0 0) 0 ≠ filled.ready 0 0) eq
  · intro delivery
    have on (i) (_ : 0 ≤ i) : (stale.state i).waiting left (.deliver 0 0) := by
      rw [noGap]
      change filled.tails 0 0 < (filled.wire 0 0).sent
      decide +kernel
    obtain ⟨i,_,offer⟩ := delivery (.deliver 0 0) rfl 0 on
    exact (by decide : Site.submit 0 0 ≠ Site.deliver 0 0) offer

  · intro i
    refine ⟨off i,?_⟩
    change (stale.state i).values left (ask 0) (.ready 0 0) 0 = 0 ∧ _
    rw [noGap]
    decide +kernel

#assert_proof_axioms partialSample
#assert_proof_axioms strict
end Q1.Progress.Extra.Submit
