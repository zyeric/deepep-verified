import CreditProjection

/-! A current suffix preserves exactness from a clean or compatible
partial scan. Exactness of a finite prefix alone does not imply this:
the SplitVote example is exact through 24, yet cannot be completed
fairly and exactly. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}


def Compatible (b : Scanner) :=
  ∀ s, b.sample (activeLane s) = none →
    (∀ f, b.flags = some f → f (activeLane s) = true) →
    ∀ l, b.sample l = none ∧ ∀ f, b.flags = some f → f l = true

theorem Together.compatible {b : Scanner} (ok : Together b) : Compatible b := by
  refine fun s no yes l => ⟨ok.samples _ _ no,?_⟩
  intro f eq
  rw [ok.flags _ eq l (activeLane s)]
  exact yes f eq

theorem Compatible.step {b : Scanner} (ok : Compatible b) (p : Ports) (o : ScanRead)
    (agree : ∀ l k r, o.flag l r = o.flag k r) : Compatible (b.tick p o) := by
  simp only [Scanner.tick]
  split
  · exact ok
  split
  · cases held : b.flags with
    | none =>
      intro s no all l
      have prev := ok s no (by simp [held])
      refine ⟨(prev l).1,?_⟩
      intro f eq
      have yes := all f eq
      obtain rfl := Option.some.inj eq
      simp only [agree l (activeLane s)]
      exact yes
    | some f =>
      intro s no _ l
      cases skipped : f (activeLane s) with
      | false => simp [Scanner.visit,skipped] at no
      | true =>
        have prev : b.sample (activeLane s) = none := by simpa [Scanner.visit,skipped] using no
        obtain ⟨clear,yes⟩ := ok s prev (by intro g eq; rw [held] at eq; cases eq; exact skipped) l
        simp [Scanner.visit,clear,yes f held]
  · unfold Scanner.finish
    split
    · exact ok
    · simp [Compatible]

def FreshAfter (u : Run a) (n : Nat) := ∀ i, n ≤ i → u.values i = current (u.cut i)

theorem compatibleAfter (base : Compatible (board u d n)) (now : FreshAfter u n)
    (le : n ≤ i) : Compatible (board u d i) := by
  induction le with
  | refl => exact base
  | @step j hj ih =>
    unfold board
    by_cases site : u.site j = .scan d
    · rw [Extra.scanStep d j site]
      apply ih.step
      intro l k r
      rw [now j hj]; rfl
    rw [Extra.scanFrame d j site]; exact ih

theorem resume (init : u.state 0 = World.initial a) (ok : Reads u d n)
    (base : Compatible (board u d n)) (now : FreshAfter u n) :
    ∀ i, ReadAt u d i := by
  intro i
  by_cases earlier : i < n
  · exact ok i earlier
  have le := Nat.le_of_not_gt earlier
  constructor
  · intro s w _
    refine ⟨i,Nat.le_refl i,?_⟩
    rw [now i le]; rfl
  · intro s r _
    refine ⟨i,Nat.le_refl i,?_⟩
    rw [raw,now i le]
    exact (Nat.min_self _).symm
  · intro _ _ full s clear
    have blank (f) (held : (board u d i).flags = some f) :
        f (activeLane s) = true := by
      have := possible u d init i f held
      omega
    exact (Scanner.empty_iff _).mpr fun l => (compatibleAfter base now le s clear blank l).1

theorem Coupled.extend (h : Coupled u c d n t fs) (base : Compatible (board u d n))
    (now : FreshAfter u n) (le : n ≤ i) :
    ∃ q xs, Coupled u c d i q (fs ++ xs) ∧ Segment a c d t q xs := by
  have every := resume h.init h.reads base now
  induction le with
  | refl => exact ⟨t,[],by rw [List.append_nil]; exact h,.initial⟩
  | @step j _ ih =>
    obtain ⟨p,xs,current,first⟩ := ih
    obtain ⟨q,ys,last,_,_,next⟩ := current.step (every j)
    exact ⟨q,xs ++ ys,by rw [←List.append_assoc]; exact next,concat first last⟩

theorem lockedScan (ok : Reads u d n) (le : i ≤ n) (live : (board u d i).exited = false)
    (full : (board u d i).cursor = 8) (none : (board u d i).sample (activeLane s) = Option.none)
    (someLane : (board u d i).empty = false) :
    board u d n = board u d i := by
  induction le with
  | refl => rfl
  | @step j _ ih =>
    have atJ := ih (fun k lt => ok k (by omega))
    by_cases site : u.site j = .scan d
    · have close := (ok j (Nat.lt_succ_self j)).exit site
      rw [atJ] at close
      exact False.elim (Bool.false_ne_true (someLane.symm.trans (close live full s none)))
    unfold board; rw [Extra.scanFrame d j site]; exact atJ

namespace SplitVote

theorem beforeClose : ∀ c, Exact run c 0 24 := fun c => exactPrefix _ rfl c _ _ fits

theorem noFairExact (v : Run input) (same : Same run v 24) (fair : v.Fair) :
    ∃ i, 24 ≤ i ∧ Breaks v 0 i := by
  have init : v.state 0 = World.initial input := same.1.symm
  have ready := same.reads rfl fits
  have here : board v 0 24 = board run 0 24 := by rw [board,board,←same.state (Nat.le_refl _)]
  obtain ⟨m,done⟩ := fair.terminates
  let endAt := max 24 m
  have prior : 24 ≤ endAt := Nat.le_max_left _ _
  rcases dichotomy v init 0 0 endAt with ⟨_,_,paired⟩ | ⟨i,_,missing⟩
  · have complete : (board v 0 endAt).exited = true :=
      (done endAt (Nat.le_max_right _ _)).exited 0
    obtain ⟨_,_,_,full,live,blank,_,_,no,_⟩ := diverge
    have frozen := lockedScan (s := 0) paired.reads prior (here.symm ▸ live)
      (here.symm ▸ full) (here.symm ▸ blank) (here.symm ▸ no)
    rw [frozen,here,live] at complete
    contradiction
  · exact ⟨i,Nat.le_of_not_gt (fun early => missing.misses (ready i early)),missing⟩

end SplitVote
#assert_proof_axioms resume
#assert_proof_axioms Coupled.extend
#assert_proof_axioms SplitVote.noFairExact
end Q1.Progress.CreditBridge.Lift
