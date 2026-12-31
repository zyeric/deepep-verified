import BMeasured
import BBranch
import BDelay
import BLoads

/-! Public composition. The fixed finite witnesses, the safe continuations
and the universal fair conclusion all use one native Pair prefix. -/
namespace Q1.Progress.Native.Joint
variable {B : Launch} {p : List Choice} {z : Pair.State} {v : Pair.Trace B} {c : D}

structure PrefixResult (B : Launch) (p : List Choice) (z : Pair.State) : Prop where
  archive : Combined B p z
  each : ∀ v : Pair.Trace B, Realizes v p →
    v.state p.length = z ∧ (∀ n, AtTime v n) ∧
    (v.Fair → Continuation B p z v ∧ Eventually (CompleteHistory v))
  choose : ∃ v, Continuation B p z v
  isolated : ∀ c, ¬ Complete (B.slice c) ((z c).cut (B.slice c)) →
    ∃ w i, Continuation B p z w ∧ p.length ≤ i ∧ Advance w c i ∧
    (∀ j, p.length ≤ j → j ≤ i → (w.channel c).cut j = (z c).cut (B.slice c)) ∧
    ∀ j, p.length ≤ j → j ≤ i+1 → ∀ e, e ≠ c → w.state j e = z e
  stamps : ∀ c d s q, 4 ≤ q → CreditBridge.covered (z c) d s q →
    ∃ x, ∀ v : Pair.Trace B, Realizes v p →
      (∀ M, p.length ≤ M → Epoch B c (v.channel c) d s q M x) ∧
      ∀ M y, Epoch B c (v.channel c) d s q M y → x = y

theorem compose (ran : Global B p z) : PrefixResult B p z := by
  refine ⟨prefixes ran,?_,⟨_,continuation ran⟩,?_,fun _ _ _ _ => finiteEpoch ran⟩
  · intro v member
    have same := member.finalState ran
    refine ⟨same,safeAt v member.init,fun fair => ?_⟩
    have yes := continueAt member.init fair member.keeps
    rw [same] at yes
    exact ⟨yes,((combined v member.init).2.2 fair).2⟩
  · intro c off
    have other : ∀ c : D, ∃ d : D, c ≠ d := by decide
    obtain ⟨d,diff⟩ := other c
    obtain ⟨w,n,route⟩ := serial ran diff
    have start : (w.channel c).cut p.length = (z c).cut (B.slice c) :=
      congrArg (fun s : Pair.State => (s c).cut (B.slice c)) route.extension.anchor
    obtain ⟨i,le,same,grow⟩ := route.extension.properties.change c p.length (by rwa [start])
    have stop : i < n := by
      apply Nat.lt_of_not_ge
      intro ge
      have done := route.done
      rw [same _ (Nat.le_of_lt route.changeover) ge,start] at done
      exact off done
    refine ⟨w,i,route.extension,le,grow,fun j lo hi => (same j lo hi).trans start,?_⟩
    intro j lo hi e ne
    have any : ∀ a b c : D, a ≠ b → c ≠ a → c = b := by decide
    have eq := any c d e diff ne
    subst e
    exact route.frozen j lo (Nat.le_trans hi stop)

theorem atPrefix (v : Pair.Trace B) (start : v.state 0 = Pair.initial B) (n) :
    PrefixResult B (tape v.offer n) (v.state n) ∧ Realizes v (tape v.offer n) :=
  ⟨compose (allChannels v start n),start,by rw [tape_length]⟩

def Bound (B : Launch) (c : D) (b : Nat) :=
  ∀ v : Pair.Trace B, v.state 0 = Pair.initial B → Cadence v → v.Fair →
    (∀ e, Extra.JointRetry (v.channel e) 36) →
    ∀ i, ¬ Complete (B.slice c) ((v.channel c).cut i) →
      ∃ e j, i ≤ j ∧ j < i+b ∧ Effective v e j

theorem noBound (large : 4 < (B.slice c).total 0 0) (b : Nat) : ¬ Bound B c b := by
  intro promise
  obtain ⟨w,base,d⟩ := lateCompletion large b
  have off := (d.fixed (late c base) (Nat.le_refl _) (by unfold late turn; omega)).2.2.2
  obtain ⟨e,j,lo,hi,move⟩ := promise w d.cold d.cadence d.fairness d.joint _ off
  exact d.noBound e j lo (by omega) move

theorem recordedUnbounded (c : D) (b : Nat) : ¬ Bound Routed.recorded c b :=
  noBound (Routed.demands c 0 0).2 b

#assert_proof_axioms compose
#assert_proof_axioms atPrefix
#assert_proof_axioms noBound
#assert_proof_axioms recordedUnbounded
end Q1.Progress.Native.Joint
