import BResponse
import BOrigin

namespace Q1.Progress.Native.Joint
variable {B : Launch} {runs : LocalRuns B} {v : Pair.Trace B}

def suffix (v : Pair.Trace B) (n : Nat) : Pair.Trace B :=
  { state := fun j => v.state (n+j)
    offer := fun j => v.offer (n+j)
    origin := by
      induction n with
      | zero => exact v.origin
      | succ n ih => exact .step ih ⟨_,v.step n⟩
    step := fun j => v.step (n+j) }

theorem split (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) (n) :
    Joined (tape v.offer n) (suffix v n) v := by
  refine ⟨cold,?_,?_,?_⟩
  · rw [tape_length]
    intro j
    induction j with
    | zero => simp [tape]
    | succ j ih =>
      rw [Nat.add_succ,tape_succ,ih,tape_succ (suffix v n).offer,List.append_assoc]
      rfl
  · rw [tape_length]; intro i; rfl
  · rw [tape_length]; intro i; rfl

theorem continueAt {p : List Choice} (cold : v.state 0 = Pair.initial B) (fair : v.Fair)
    (saved : tape v.offer p.length = p) :
    Continuation B p (v.state p.length) v := by
  have past := split v cold p.length
  have all := past.finish (past.fair.mp fair)
  change Continuation B (tape v.offer p.length) (v.state p.length) v at all
  rw [saved] at all
  exact all

theorem alternatingFair (cold : Started runs) :
    (interleave runs).Fair ↔ ∀ c, (runs c).Fair :=
  forall_congr' fun c => (alternating cold c).fair

def Cadence (v : Pair.Trace B) := ∀ i, (v.offer i).channel = side i

def restart (runs : LocalRuns B) (n : Nat) : LocalRuns B := fun c =>
  single (B.slice c) (tape (runs c).offer (localIndex c n))

theorem restartAt (runs : LocalRuns B) (n j : Nat) :
    let x := interleave (restart runs n)
    (j < n → x.offer j = (interleave runs).offer j) ∧
      (n ≤ j → ∀ l, (x.offer j).offer.sample l = none) := by
  let c := side j
  let h := tape (runs c).offer (localIndex c n)
  change (j < n → Choice.mk c (retain h (roundChoice (B.slice c)) (j/2)) = Choice.mk c ((runs c).offer (j/2))) ∧
    (n ≤ j → ∀ l, (retain h (roundChoice (B.slice c)) (j/2)).sample l = none)
  have len : h.length = localIndex c n := tape_length _ _
  have pos : c.val = j%2 := rfl
  constructor
  · intro lt
    have inside : j/2 < h.length := by unfold localIndex at *; omega
    simp [retain,h,tape,show j/2 < localIndex c n by omega]
  · intro ge l
    rw [past h _ (by unfold localIndex at *; omega)]
    rfl

theorem restartSafe (runs : LocalRuns B) (n : Nat) :
    let w := interleave runs
    let v := interleave (restart runs n)
    Cadence v ∧ (∀ i, n ≤ i → ∀ l, (v.offer i).offer.sample l = none) ∧
      Continuation B (tape w.offer n) (w.state n) v ∧
      ∀ j, j ≤ n → tape v.offer j = tape w.offer j ∧ v.state j = w.state j := by
  let w := interleave runs
  let v := interleave (restart runs n)
  have fair : v.Fair :=
    (alternatingFair (runs := restart runs n) (fun _ => rfl)).mpr (fun _ => singleFair _ _)
  have eq : tape v.offer n = tape w.offer n := List.map_congr_left
    (fun i h => (restartAt runs n i).1 (List.mem_range.mp h))
  have old := agrees (v := v) (w := w) rfl rfl eq
  refine ⟨fun i => rfl,fun i => (restartAt runs n i).2,?_,old⟩
  have same : tape v.offer (tape w.offer n).length = tape w.offer n := by rwa [tape_length]
  have ok := continueAt (v := v) rfl fair same
  rw [tape_length,(old n (Nat.le_refl _)).2] at ok
  exact ok

#assert_proof_axioms split
#assert_proof_axioms continueAt
#assert_proof_axioms alternatingFair
#assert_proof_axioms restartAt
#assert_proof_axioms restartSafe
end Q1.Progress.Native.Joint
