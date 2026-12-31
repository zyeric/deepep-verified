import EAMonitorFullProvider
import EAMonitorFullLongest

/-! External entry points for a raw list and a single proposed extension.
The witness must use the same choices, including every raw lane offer.
The running test uses no candidate completion or fairness oracle. -/
namespace Q1.Progress.Evening.Monitor.AllWords
open CreditBridge CreditBridge.Lift Viability
variable {l : Launch} {p : List Choice} {x : Cursor l}

theorem ledger_of_list (l : Launch) (p : List Choice) :
    (run l p).ledger = atCut (Native.extend l p) p.length := by
  let v := Native.extend l p
  have cold : v.state 0 = Pair.initial l := rfl
  have tape : Native.tape v.offer p.length = p := Native.kept p (Pair.choose l)
  have h := (correct cold p.length).ledger
  rw [atTime,tape] at h
  exact h

theorem clock (l : Launch) (p : List Choice) : (run l p).ledger.elapsed = p.length := by
  rw [ledger_of_list] <;> rfl

theorem agree (l : Launch) (p : List Choice) :
    (run l p).strict = none ↔ (run l p).rejected = none ∧ (run l p).noOrigin = none := by
  let v := Native.extend l p
  have cold : v.state 0 = Pair.initial l := rfl
  have tape : atTime v p.length = run l p :=
    congrArg (run l) (Native.kept p (Pair.choose l))
  rw [←tape,full_pass cold,guard_iff cold,words_iff cold,full_iff cold]

theorem list_strict (l : Launch) (p : List Choice) :
    (run l p).strict = none ↔ ∃ v : Pair.Trace l,
      v.state 0 = Pair.initial l ∧ Native.tape v.offer p.length = p ∧
      v.Fair ∧ Streams v ∧ ∀ n, Backed v n := by
  constructor
  · intro ok
    let a := Native.extend l p
    have cold : a.state 0 = Pair.initial l := rfl
    have tape : Native.tape a.offer p.length = p := Native.kept p (Pair.choose l)
    have full := (full_pass cold p.length).mp (by rw [atTime,tape]; exact ok)
    obtain ⟨v,same,fair,paths,history⟩ := (full_maximal cold p.length).mp full
    exact ⟨v,same.1.symm.trans cold,
      (same.retained.tape p.length (Nat.le_refl _)).trans tape,fair,paths,history⟩
  rintro ⟨v,cold,tape,fair,paths,history⟩
  have ok : Full v p.length :=
    (full_iff cold p.length).mpr ⟨before ((fixed_iff cold fair).mpr paths) _,history _⟩
  have yes := (full_pass cold p.length).mpr ok
  rw [atTime,tape] at yes
  exact yes

def check (x : Cursor l) (k : Choice) :=
  endpoints x.ledger k && consistent x.ledger (enter x.ledger k) k

theorem candidate (kept : run l p = x) (ok : x.strict = none) (k : Choice) :
    check x k = true ↔ ∃ v : Pair.Trace l,
      v.state 0 = Pair.initial l ∧ Native.tape v.offer p.length = p ∧
      v.offer p.length = k ∧ v.Fair ∧ Streams v ∧ ∀ n, Backed v n := by
  have accept : check x k = true ↔ (run l (p ++ [k])).strict = none := by
    rw [snoc_run,kept]
    change check x k = true ↔ mark x.strict x.ledger.elapsed (check x k) = none
    rw [ok]
    cases check x k <;> simp [mark]
  rw [accept,list_strict]
  apply exists_congr
  intro v
  rw [List.length_append,List.length_singleton,Native.tape_succ,List.append_singleton_inj,
      and_assoc (a := Native.tape v.offer p.length = p)]

#assert_proof_axioms ledger_of_list
#assert_proof_axioms clock
#assert_proof_axioms agree
#assert_proof_axioms list_strict
#assert_proof_axioms candidate
end Q1.Progress.Evening.Monitor.AllWords
