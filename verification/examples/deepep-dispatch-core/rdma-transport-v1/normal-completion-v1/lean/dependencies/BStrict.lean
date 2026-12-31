import BCeiling

namespace Q1.Progress.Native.Joint.Potential
variable {B : Launch} {p : List Choice} {z : Pair.State} {c : D} {v : Pair.Trace B} {i n : Nat}

def weight (B : Launch) (z : Pair.State) :=
  total (fun c => score ((z c).cut (B.slice c)))

def budget (B : Launch) := total (fun c => limit (B.slice c))

def slack (B : Launch) (z : Pair.State) :=
  total (fun c => excess (B.slice c) ((z c).cut (B.slice c)))

theorem monotone (v : Pair.Trace B) (le : i ≤ n) :
    Tracks (weight B (v.state i)) (weight B (v.state n))
      (∀ c, (v.channel c).cut i = (v.channel c).cut n) :=
  all fun c => grows ((v.channel c).grows le)

theorem sharp (done : End v n) :
    weight B (v.state n) + 2 * slack B (v.state n) = budget B ∧ slack B (v.state n) ≤ 32 := by
  have x := finalScore (done.done.complete 0)
  have y := finalScore (done.done.complete 1)
  rw [weight,slack,budget,twoEntries,twoEntries,twoEntries]
  change score ((v.channel 0).cut n) + score ((v.channel 1).cut n) +
    2 * (excess (B.slice 0) ((v.channel 0).cut n) + excess (B.slice 1) ((v.channel 1).cut n)) =
      limit (B.slice 0) + limit (B.slice 1) ∧
    excess (B.slice 0) ((v.channel 0).cut n) + excess (B.slice 1) ((v.channel 1).cut n) ≤ 32
  omega

theorem upper (ran : Global B p z) : weight B z ≤ budget B := by
  have ext := continuation ran
  obtain ⟨j,_,lt,_,_,_,done⟩ := ext.suffix
  have lower := (monotone (extend B p) (Nat.le_of_lt lt)).le
  rw [ext.anchor] at lower
  have final := sharp done
  omega

theorem reachable (state : Pair.Reach B z) : weight B z ≤ budget B := by
  obtain ⟨_,ran⟩ := globalReach.mp state
  exact upper ran

theorem strict (v : Pair.Trace B) (i : Nat) :
    weight B (v.state i) < weight B (v.state (i+1)) ↔ ∃ c, Effective v c i := by
  have h := monotone v (Nat.le_succ i)
  constructor
  · intro up
    have changed : ∃ c, (v.channel c).cut (i+1) ≠ (v.channel c).cut i := by
      apply Classical.byContradiction
      intro none
      have same (c) : (v.channel c).cut (i+1) = (v.channel c).cut i :=
        Classical.byContradiction fun ne => none ⟨c,ne⟩
      apply (Nat.ne_of_lt up)
      exact congrArg total (funext (fun c => congrArg score (same c).symm))
    obtain ⟨c,ne⟩ := changed
    have pick : (v.offer i).channel = c := by
      apply Classical.byContradiction
      intro other
      exact ne (congrArg (fun x : World => x.cut (B.slice c)) (Pair.isolated (v.step i) c other))
    exact ⟨c,pick,(v.channel c).grows (Nat.le_succ _),ne,fun d diff =>
      Pair.isolated (v.step i) d (fun eq => diff (eq.symm.trans pick))⟩
  · rintro ⟨c,move⟩
    exact Nat.lt_of_le_of_ne h.le fun eq => move.strict (h.equal eq c).symm

theorem recognized (cold : v.state 0 = Pair.initial B) (i : Nat) :
    weight B (v.state i) < weight B (v.state (i+1)) ↔
      Advance v (v.offer i).channel i := by
  rw [strict]
  constructor
  · rintro ⟨c,move⟩
    have picked := move.chosen
    rw [picked]
    exact advance cold move
  · exact fun h => ⟨_,h.effective⟩

#assert_proof_axioms monotone
#assert_proof_axioms sharp
#assert_proof_axioms upper
#assert_proof_axioms reachable
#assert_proof_axioms strict
#assert_proof_axioms recognized
end Q1.Progress.Native.Joint.Potential
