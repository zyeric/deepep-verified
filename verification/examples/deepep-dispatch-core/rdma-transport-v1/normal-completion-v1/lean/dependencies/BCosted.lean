import BCount
import BRetryBound

/-! Quantitative version on the very same completion path. A positive
count covers any unfinished designated channel. The count charges
strict changes only, not attempts, time slots or physical latency. -/
namespace Q1.Progress.Native.Joint.Potential
variable {B : Launch} {p : List Choice} {z : Pair.State} {v : Pair.Trace B}

structure Costed (B : Launch) (p : List Choice) (z : Pair.State)
    (v : Pair.Trace B) (n : Nat) : Prop where
  execution : Continuation B p z v
  positive : 0 < n
  ends : End v (p.length+n)
  replay : ∃ q : List Choice, q.length = n ∧ tape v.offer (p.length+n) = p ++ q ∧
    CommVerify.replay (Pair.tick B) q z = some (v.state (p.length+n))
  exactChanges : ∀ i, i ∈ changes v p.length n ↔
    p.length ≤ i ∧ i < p.length+n ∧ Advance v (v.offer i).channel i
  bounded : weight B z + (changes v p.length n).length +
    2 * slack B (v.state (p.length+n)) ≤ budget B
  progress : ∀ c, ¬ Complete (B.slice c) ((z c).cut (B.slice c)) →
    ∃ i, i ∈ changes v p.length n ∧ Advance v c i ∧
      ∀ k, p.length ≤ k → k ≤ i → (v.channel c).cut k = (z c).cut (B.slice c)

theorem costed (execution : Continuation B p z v) : ∃ n, Costed B p z v n := by
  obtain ⟨j,q,lt,_,same,run,endAt⟩ := execution.suffix
  have count := congrArg List.length same
  rw [tape_length,List.length_append] at count
  subst j
  have bound := attained (t := p.length) (n := q.length) endAt
  rw [execution.anchor] at bound
  refine ⟨q.length,execution,by omega,endAt,⟨q,rfl,same,run⟩,each execution.properties.cold _ _,bound,?_⟩
  intro c off
  have atZ : (v.channel c).cut p.length = (z c).cut (B.slice c) :=
    congrArg (fun y : Pair.State => (y c).cut (B.slice c)) execution.anchor
  obtain ⟨i,lo,unchanged,step⟩ := execution.properties.change c p.length (by rwa [atZ])
  have hi : i < p.length + q.length := by
    apply Nat.lt_of_not_ge
    intro le
    have done := endAt.done.complete c
    rw [unchanged _ (Nat.le_of_lt lt) le,atZ] at done
    exact off done
  exact ⟨i,(listed _ _ _ _).mpr ⟨lo,hi,c,step.effective⟩,step,
    fun _ ge le => (unchanged _ ge le).trans atZ⟩

theorem finite (ran : Global B p z) :
    PrefixResult B p z ∧ (∃ v n, Costed B p z v n) ∧
    ∀ v : Pair.Trace B, Realizes v p → v.Fair → ∃ n, Costed B p z v n := by
  have result := compose ran
  obtain ⟨w,yes⟩ := result.choose
  exact ⟨result,⟨w,costed yes⟩,fun v h fair => costed (((result.each v h).2.2 fair).1)⟩

#assert_proof_axioms costed
#assert_proof_axioms finite
end Q1.Progress.Native.Joint.Potential
