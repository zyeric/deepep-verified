import W2Congruence
import EAMonitorFullChoice

/-! Give A's finite list to both consumers. The strict flag controls
the A provider only. The record projection exists even on rejection.
Native.extend supplies a representative, not an assumption on its tail. -/
namespace W2.Stream.Tape
open Q1.Progress Q1.Progress.Output
open Q1.Progress.Evening.Monitor.AllWords
open Q1.Progress.Output.Dispatch.W2Cut (next_iff)
set_option maxHeartbeats 1600000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}

theorem offers (v : Pair.Trace B) (n : Nat) (i : Nat) (hi : i < n) :
    (Native.tape v.offer n)[i]? = some (v.offer i) := by
  simp [Native.tape,hi]

theorem retained (cold : v.state 0 = Pair.initial B) (n : Nat) :
    Viability.PairedSame v (Native.extend B (Native.tape v.offer n)) n := by
  let t := Native.tape v.offer n
  let w := Native.extend B t
  have h : Native.tape w.offer t.length = t := Native.kept t (Pair.choose B)
  have eq : Native.tape w.offer n = Native.tape v.offer n := by
    rw [show t.length = n from Native.tape_length _ _] at h
    exact h
  refine ⟨cold,fun i lt => Option.some.inj ?_⟩
  exact (offers v n i lt).symm.trans
    ((congrArg (fun z : List Choice => z[i]?) eq.symm).trans (offers w n i lt))

def fromList (a : ∀ d, Direct.Bytes B d) (m : Mode) (p : List Choice) :=
  recorded a (v := Native.extend B p) rfl (m.policy _) p.length

theorem atActual (cold : v.state 0 = Pair.initial B) (n : Nat)
    (a : ∀ d, Direct.Bytes B d) (m : Mode) :
    fromList a m (Native.tape v.offer n) = recorded a cold (m.policy v) n ∧
    ((run B (Native.tape v.offer n)).strict = none ↔ Q1.Progress.Evening.Provider v n) := by
  refine ⟨?_,provider_iff cold n⟩
  rw [fromList,Native.tape_length]
  exact (localOnly (retained cold n) cold a m).symm

theorem next (h : Q1.Progress.Evening.Provider v n) :
    check (run B (Native.tape v.offer n)) (v.offer n) = true ↔
    Q1.Progress.Evening.Provider v (n+1) := by
  have ok := (provider_iff h.cold n).mpr h
  rw [← provider_iff h.cold (n+1),atTime,Native.tape_succ,snoc_run]
  let x := atTime v n
  change check x (v.offer n) = true ↔
    Q1.Progress.Evening.Monitor.AllWords.mark x.strict x.ledger.elapsed (check x (v.offer n)) = none
  rw [show x.strict = none from ok]
  cases check x (v.offer n) <;> simp [Q1.Progress.Evening.Monitor.AllWords.mark]

#assert_proof_axioms retained
#assert_proof_axioms atActual
#assert_proof_axioms next
end W2.Stream.Tape
