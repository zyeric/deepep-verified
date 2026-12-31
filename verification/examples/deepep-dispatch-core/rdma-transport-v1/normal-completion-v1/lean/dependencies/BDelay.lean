import BClient

/-! Bounded fresh retries do not put a finite uniform bound on the
next effective step. Even the peer can already be completely drained.
The schedule alternates and the very same execution eventually ends. -/
namespace Q1.Progress.Native.Joint
open Extra (JointRetry ExactAt)
open Extra.Reports (bad)
variable {B : Launch} {v : Pair.Trace B} {c : D}

def late (c : D) (k : Nat) := turn c (18*k)

structure Delay (v : Pair.Trace B) (c : D) (base budget : Nat) : Prop where
  cold : v.state 0 = Pair.initial B
  cadence : Cadence v
  fairness : v.Fair
  safe : Contract v
  joint : ∀ e, JointRetry (v.channel e) 36
  fixed : ∀ j, late c base ≤ j → j ≤ late c (base+budget) →
    (∀ e, (v.channel e).cut j = (v.channel e).cut (late c base)) ∧
    (∀ e, e ≠ c → Complete (B.slice e) ((v.channel e).cut j)) ∧
    Ready (B.slice c) ((v.channel c).cut j) (.issue 0 0) ∧ ¬ Complete (B.slice c) ((v.channel c).cut j)
  calls : ∀ k, base ≤ k → k < base+budget →
    let t := turn c (bad k)
    let u := v.channel c
    let word := Word.report 0 (Extra.Rows.row k) 0
    late c base ≤ t ∧ t < late c (base+budget) ∧
    (u.state t).asks (B.slice c) 0 (u.site t) = some word ∧ u.values t word 0 = 0 ∧
    word.value (u.cut t) = 4 ∧ ExactAt u (t+36)

theorem Delay.noBound {base budget : Nat} (lag : Delay v c base budget) :
    ∀ e j, late c base ≤ j → j < late c base + 36*budget → ¬ Effective v e j := by
  intro e j lo hi move
  have left := (lag.fixed j lo (by unfold late turn at *; omega)).1 e
  have right := (lag.fixed (j+1) (by omega) (by unfold late turn at *; omega)).1 e
  exact move.strict (right.trans left.symm)

theorem lateCompletion (large : 4 < (B.slice c).total 0 0) (budget : Nat) :
    ∃ v : Pair.Trace B, ∃ base, Delay v c base budget := by
  obtain ⟨i,h0⟩ := (singleFair (B.slice 0) []).terminates
  obtain ⟨j,h1⟩ := (singleFair (B.slice 1) []).terminates
  let T := max i j
  have peer (e : D) (n : Nat) (lo : T ≤ n) :
      Complete (B.slice e) ((single (B.slice e) []).cut n) := by
    rcases two e with eq|eq
    · subst e; exact h0 n (Nat.le_trans (Nat.le_max_left _ _) lo)
    · subst e; exact h1 n (Nat.le_trans (Nat.le_max_right _ _) lo)
  obtain ⟨u,init,_,fair,retry,b,_,_,lag,_⟩ := Extra.Reports.long large (T+budget)
  let rows := withPeer B c u
  let w := interleave rows
  have cold : Started rows := starts init
  have self : Alternates c (w.channel c) u := by
    have eq := alternating cold c
    unfold rows at eq
    rwa [withSelf] at eq
  have other (e : D) (ne : e ≠ c) : Alternates e (w.channel e) (single (B.slice e) []) := by
    have eq := alternating cold e
    unfold rows at eq
    rwa [withOther _ ne] at eq
  have live : w.Fair := by
    intro e
    by_cases eq : e = c
    · subst e; exact self.fair.mpr fair
    · exact (other e eq).fair.mpr (singleFair _ _)
  have finished (e : D) (ne : e ≠ c) (n : Nat) (hi : late c (b+T) ≤ n) :
      Complete (B.slice e) ((w.channel e).cut n) := by
    rw [Run.cut,(other e ne).clock]
    exact peer _ _ (by unfold late turn at hi; unfold localIndex; omega)
  have flat (n) (lo : late c (b+T) ≤ n) (hi : n ≤ late c (b+T+budget)) :
      (w.channel c).cut n = u.cut (18*b) ∧
      Ready (B.slice c) ((w.channel c).cut n) (.issue 0 0) ∧
      ¬ Complete (B.slice c) ((w.channel c).cut n) := by
    rw [Run.cut,self.clock]
    exact lag.1 (localIndex c n) (by unfold late turn at lo; unfold localIndex; omega)
      (by unfold late turn at hi; unfold localIndex; omega)
  refine ⟨w,b+T,rfl,fun _ => rfl,live,contract w rfl live,?_,?_,?_⟩
  · intro e
    by_cases eq : e = c
    · subst e; exact self.retry retry
    · exact (other e eq).retry (exactCycles _)
  · intro n lo hi
    refine ⟨?_,fun e ne => finished e ne n lo,(flat n lo hi).2⟩
    intro e
    by_cases eq : e = c
    · subst e
      exact (flat n lo hi).1.trans ((flat _ (Nat.le_refl _) (Nat.le_trans lo hi)).1.symm)
    · rw [Run.cut,(w.channel e).stays (finished e eq _ (Nat.le_refl _)) _ lo]; rfl
  · intro k lo hi
    obtain ⟨ask,wrong,now,exactAt⟩ := lag.2 k (by omega) (by omega)
    have small := Extra.Reports.small k
    refine ⟨by unfold late turn bad; omega,by unfold late turn bad; omega,?_,?_,?_,?_⟩
    · rw [self.states,self.sites]; exact ask
    · rw [self.loads]; exact wrong
    · rw [self.cuts]; exact now
    · rw [show turn c (bad k) + 36 = turn c (bad k+18) by unfold turn; omega]
      rw [ExactAt,self.loads,self.cuts]; exact exactAt

#assert_proof_axioms Delay.noBound
#assert_proof_axioms lateCompletion
end Q1.Progress.Native.Joint
