import ODMissCounter
import ODPostCoverage

/-! Charge only explicit proposals below the live publication after
the native floor is applied. The counter at cut p excludes tick p. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
open Q1.Progress.Evening (AtRead monotone)
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

variable {B : Launch} {v : Pair.Trace B} {c : D} {w : Word} {l : L} {z k : Nat}

def PhaseAt (v : Pair.Trace B) (c : D) (w : Word) (l : L) (p b : Nat) : Prop :=
  ∀ i, p ≤ i → w.value ((v.channel c).cut p) = w.value ((v.channel c).cut i) →
    AtRead (v.channel c) i w l → ¬ OffersAt (v.channel c) i w l p →
    count (event (v.channel c) w l) i < count (event (v.channel c) w l) p + b

/-- Every strict write reopens a local quota. Cut zero has its own
quota since an arbitrary warm start may lack a source history. -/
def PhaseLimit (v : Pair.Trace B) (c : D) (w : Word) (l : L) (z k : Nat) : Prop :=
  ∀ p, Written v (.put c w p) → PhaseAt v c w l p (if p = 0 then z else k)

def PositiveLimit (v : Pair.Trace B) (c : D) (w : Word) (l : L) (k : Nat) : Prop :=
  ∀ p, 0 < p → Written v (.put c w p) → PhaseAt v c w l p k

theorem PositiveLimit.withSeed (h : PositiveLimit v c w l k) (seed : SeedCoverage v) :
    PhaseLimit v c w l 0 k := by
  intro p wr
  by_cases zero : p = 0
  · subst p
    intro i _ _ ask fail
    exact (fail (seed c w l i ask)).elim
  rw [ite_eq_right zero]
  exact h p (Nat.pos_of_ne_zero zero) wr

/-- The prefix through i can only spend one new quota per strict rise.
The value difference safely overcounts jumps of more than one. -/
theorem phase_count (h : PhaseLimit v c w l z k) (i : Nat) :
    count (event (v.channel c) w l) (i+1) ≤
      z + k * (w.value ((v.channel c).cut i) - w.value ((v.channel c).cut 0)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    apply Nat.le_of_not_gt
    intro over
    obtain ⟨j,ji,atCap,hit⟩ := first_excess over
    obtain ⟨ask,stale⟩ := (event_iff _ _ _ _).mp hit
    obtain ⟨p,pj,wr,same⟩ := atState v c w j
    have fail : ¬ OffersAt (v.channel c) j w l p := by
      intro ok
      have low := (offersAt_iff ask pj).mp ok
      exact stale (Nat.le_antisymm (Q1.Progress.Evening.Interval.upper _ _ _ _)
        (Nat.le_trans (Nat.le_of_eq same.symm) low))
    have spend := h p wr j pj same ask fail
    cases p with
    | zero =>
      change count (event (v.channel c) w l) j < 0 + z at spend
      rw [Nat.zero_add] at spend
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq atCap.symm)) spend
    | succ p =>
      rw [ite_eq_right (Nat.succ_ne_zero p)] at spend
      have ji' := Nat.le_of_lt_succ ji
      have prev := ih p (Nat.lt_of_lt_of_le (show p < j from pj) ji')
      have rise : w.value ((v.channel c).cut p) < w.value ((v.channel c).cut i) :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq (wr.2 p (Nat.lt_succ_self _)) same)
          (monotone (v.channel c) w ji')
      have base := monotone (v.channel c) w (Nat.zero_le p)
      have inc : w.value ((v.channel c).cut p) - w.value ((v.channel c).cut 0) + 1 ≤
          w.value ((v.channel c).cut i) - w.value ((v.channel c).cut 0) := by omega
      have scaled := Nat.mul_le_mul_left k inc
      rw [Nat.mul_succ] at scaled
      omega

#assert_proof_axioms PhaseAt
#assert_proof_axioms PhaseLimit
#assert_proof_axioms PositiveLimit
#assert_proof_axioms PositiveLimit.withSeed
#assert_proof_axioms phase_count
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
