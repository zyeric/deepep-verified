import ProgressPressure

namespace Q1.Progress
namespace Drop
variable {a : Input} {s : S} {d : D} {t u : Nat} {x : World}

theorem sameToken (hit : t ∈ a.tokens d s) (other : u ∈ a.tokens d s)
    (same : a.ticket d s t = a.ticket d s u) : t = u := by
  have back := a.lookup hit
  rw [← back,← a.lookup other]
  simp only [same]
  rfl

/-- No failed CAS can free a lock. The holder is uniquely identified
by its dense ticket, even though action sites use original positions. -/
theorem hold (hit : t ∈ a.tokens d s)
    (held : ((x.tx s).lane d).held = some (a.ticket d s t)) (k read)
    (different : k ≠ .mark s t d) :
    ((x.advance a k read).tx s).lane d = (x.tx s).lane d := by
  have off : k.tx read s ≠ .mark t d := by
    cases k <;> simp [Site.tx] at different ⊢ <;> split <;> simp_all
  simp only [World.advance]
  generalize k.tx read s = op at *
  cases op with
  | rest => rfl
  | start => simp only [Tx.attempt]; split <;> rfl
  | mark j e =>
    simp only [Tx.attempt]
    split
    · rename_i fires
      dsimp only
      split
      · rename_i same; subst e
        have dist : a.ticket d s t ≠ a.ticket d s j :=
          fun eq => off (by rw [sameToken hit fires.1 eq])
        simp [Lane.mark,held,dist]
      · rfl
    · rfl

theorem noRelease (hx : World.Reach a x) (hit : t ∈ a.tokens d s)
    (held : ((x.tx s).lane d).held = some (a.ticket d s t)) :
    let v := run hx (.mark s t d)
    Missing v (.mark s t d) ∧ ∀ i, ((v.state i).tx s).lane d = (x.tx s).lane d := by
  apply excludeWhen hx _ (fun y => (y.tx s).lane d = (x.tx s).lane d) rfl
  · intro y valid eq
    have owner := ((valid.tx s).lane d).holder _ (eq.symm ▸ held)
    obtain ⟨u,other,packed,same⟩ := owner.1
    exact ⟨hit,sameToken other hit same ▸ packed,owner.2⟩
  · intro y _ eq k read ne
    exact (hold hit (eq.symm ▸ held) k read ne).trans eq

#assert_proof_axioms noRelease
end Drop

namespace Cases
open Drop

theorem contender : World.Reach left racing := walk.reach .initial _

def abandoned := run contender (.mark 0 2 0)

theorem withoutHolder :
    Missing abandoned (.mark 0 2 0) ∧ abandoned.FairKind .transport ∧
    abandoned.FairKind .copy ∧ neverDone abandoned ∧
    (∀ i, (abandoned.state i).ready 0 0 = 0 ∧
       (((abandoned.state i).tx 0).lane 0).held = some 1) ∧
    ∀ i, ∃ j, i ≤ j ∧ abandoned.site j = .mark 0 0 0 ∧
      (abandoned.state j).waiting left (.mark 0 0 0) ∧
      ((abandoned.state (j+1)).tx 0).lane 0 = ((abandoned.state j).tx 0).lane 0 := by
  have hit : 2 ∈ left.tokens 0 0 := by decide +kernel
  obtain ⟨h,lane⟩ := noRelease contender hit (by decide +kernel)
  have saved (i) : ((abandoned.state i).tx 0).lane 0 = (racing.tx 0).lane 0 := lane i
  have pending (i) : (abandoned.state i).waiting left (.mark 0 0 0) := by
    have job : ((abandoned.state i).tx 0).packed 0 = true := by
      induction i with
      | zero => change (racing.tx 0).packed 0 = true; decide +kernel
      | succ i ih => exact ((abandoned.move i).jobs 0).packed 0 ih
    refine ⟨by decide +kernel,job,?_⟩
    rw [saved i]
    decide +kernel
  refine ⟨h,h.fair _ (by decide),h.fair _ (by decide),h.stalls,?_,?_⟩
  · intro i
    rw [World.ready,saved i]
    decide +kernel
  intro i
  obtain ⟨j,hj,tryAgain⟩ := h.others _ (listed (pending i)) (by decide) i
  exact ⟨j,hj,tryAgain,pending j,(saved (j+1)).trans (saved j).symm⟩

#assert_proof_axioms withoutHolder
end Cases
end Q1.Progress
