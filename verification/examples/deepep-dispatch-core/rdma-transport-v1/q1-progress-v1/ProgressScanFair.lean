import ProgressScan
import ProgressSendFair

namespace Q1.Progress

/-- Follow actual time, allowing unrelated attempts between two local
instructions. The proof only needs the first scheduled instruction. -/
theorem firstVisit {α : Type} (x : Nat → α) (fires : Nat → Prop)
    (stay : ∀ i, ¬ fires i → x (i+1) = x i) {i}
    (visit : ∃ j, i ≤ j ∧ fires j) :
    ∃ j, i ≤ j ∧ fires j ∧ x j = x i := by
  obtain ⟨j,h,hj⟩ := visit
  have reaches (k) (hk : i ≤ k) : x k = x i ∨ ∃ u, i ≤ u ∧ fires u ∧ x u = x i := by
    induction hk with
    | refl => exact .inl rfl
    | @step m hm ih =>
      rcases ih with eq | found
      · by_cases f : fires m
        · exact .inr ⟨m,hm,f,eq⟩
        · exact .inl ((stay m f).trans eq)
      · exact .inr found
  exact (reaches j h).elim (fun e => ⟨j,h,hj,e⟩) id

namespace Scanner
open CommVerify.Readers
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)

-- A set of possible local states late in a run. No assumption requires
-- the cursor, the retained partial minimum or the sampled flags to settle.
structure Orbit (p : Ports) (P : Scanner → Prop) : Prop where
  member : ∃ x, P x
  running : ∀ x, P x → x.exited = false
  step : ∀ x, P x → P (x.tick p (latest p))

variable {p : Ports} {P : Scanner → Prop}

def row (x : Scanner) (p : Ports) (r : R) : Scanner :=
  x.visit p (latest p) r (fun _ => (p r).retired)

theorem Orbit.whole (o : Orbit p P) {x} (member : P x)
    (clear : x.flags = none) (h : x.cursor < 8) :
    P (x.row p ⟨x.cursor,h⟩) := by
  let r : R := ⟨x.cursor,h⟩
  have first : P (x.observe p (latest p) r) := by
    simpa [tick,o.running x member,h,clear,r] using o.step x member
  have second := o.step _ first
  rw [tick,ite_eq_right (by simp [o.running _ first])] at second
  simpa [observe,latest,h,r,row,visit] using second

theorem Orbit.drain (o : Orbit p P) (inv : Scanner → Prop)
    (preserve : ∀ x, inv x → ∀ h : x.cursor < 8, inv (x.row p ⟨x.cursor,h⟩))
    {x} (member : P x) (clear : x.flags = none) (base : inv x) :
    ∃ y, P y ∧ ¬ y.cursor < 8 ∧ inv y := by
  have advance (fuel : Nat) {z : Scanner} (m : P z) (flags : z.flags = none)
      (old : inv z) (bound : 8 ≤ z.cursor + fuel) :
      ∃ y, P y ∧ ¬ y.cursor < 8 ∧ inv y := by
    induction fuel generalizing z with
    | zero => exact ⟨z,m,by omega,old⟩
    | succ k ih =>
      by_cases h : z.cursor < 8
      · exact ih (o.whole m flags h) rfl (preserve z old h)
          (by change 8 ≤ z.cursor + 1 + k; omega)
      · exact ⟨z,m,h,old⟩
  exact advance 8 member clear base (by omega)

theorem Orbit.wrap (o : Orbit p P) {x} (member : P x) (last : ¬ x.cursor < 8) :
    x.empty = false ∧ P ({issued := x.paid} : Scanner) := by
  have h : P x.finish := by simpa [tick,o.running x member,last] using o.step x member
  cases e : x.empty with
  | false => exact ⟨rfl,by simpa [finish,e] using h⟩
  | true =>
    have bad := o.running _ h
    simp [finish,e] at bad

/-- An unfinished old scan may have seen all zeros. Complete it first.
Even an unfinished flag/report pair does not require a fresh old flag. -/
theorem Orbit.restart (o : Orbit p P) : ∃ issued, P ({issued := issued} : Scanner) := by
  obtain ⟨x,hx⟩ := o.member
  have complete {z} (hz : P z) (clear : z.flags = none) :
      ∃ issued, P ({issued := issued} : Scanner) := by
    obtain ⟨y,m,last,_⟩ := o.drain (fun _ => True) (by intros; trivial) hz clear trivial
    exact ⟨_,(o.wrap m last).2⟩
  by_cases h : x.cursor < 8
  · cases e : x.flags with
    | none => exact complete hx e
    | some f =>
      have m : P (x.visit p (latest p) ⟨x.cursor,h⟩ f) := by
        simpa [tick,o.running x hx,h,e] using o.step x hx
      exact complete m rfl
  · exact ⟨_,(o.wrap hx h).2⟩

theorem Orbit.exit (o : Orbit p P) (retired : ∀ r, (p r).retired = true) : False := by
  obtain ⟨_,h⟩ := o.restart
  have keep (x : Scanner) (all : ∀ l, x.sample l = none) (k : x.cursor < 8) :
      ∀ l, (x.row p ⟨x.cursor,k⟩).sample l = none := by simp [row,visit,retired,all]
  obtain ⟨z,m,last,all⟩ := o.drain (fun x => ∀ l, x.sample l = none) keep h rfl (fun _ => rfl)
  exact Bool.false_ne_true ((o.wrap m last).1.symm.trans ((empty_iff z).mpr all))

/-- At a live constant column the first fresh row initializes the minimum,
the other seven preserve it, and payment returns the full difference. -/
theorem Orbit.issue (o : Orbit p P) (s : S) (old count : Nat)
    (fixed : ∀ x, P x → x.issued s = old)
    (live : ∀ r, (p r).retired = false)
    (caught : ∀ r, (p r).report s = count)
    (enough : old + 2 ≤ count) : False := by
  obtain ⟨_,h⟩ := o.restart
  let inv (x : Scanner) := x.sample (activeLane s) =
    if x.cursor = 0 then none else some count
  have keep (x : Scanner) (before : inv x) (k : x.cursor < 8) : inv (x.row p ⟨x.cursor,k⟩) := by
    unfold inv at *
    by_cases zero : x.cursor = 0 <;>
      simp [row,visit,latest,live,caught,before,Credit.merge,zero]
  obtain ⟨z,m,last,all⟩ := o.drain inv keep h rfl rfl
  have seen : z.sample (activeLane s) = some count := by
    simpa [inv,show z.cursor ≠ 0 by omega] using all
  have final : z.paid s = old := fixed _ (o.wrap m last).2
  have gate : 2 ≤ count - old := by omega
  simp [paid,seen,fixed z m,Credit.commitHead,gate] at final
  omega

#assert_proof_axioms Orbit.issue
#assert_proof_axioms Orbit.exit
end Scanner
end Q1.Progress
