import BFixedBill

/-! The scan cursor alone can stay still while flags are read. Count a
positive retired sample immediately, and count the other lanes only when
their reports are read. Each row contributes once before a closing scan. -/
namespace Q1.Progress.Native.Joint
open CreditBridge (board RangeVote Since)
open N9.CoordinatorWindow.Projected (activeLane)
variable {a : Input} {u v : Run a} {d : D} {s : S} {r : R}
variable {i j k m n f N : Nat}

def rowCount (x : Scanner) (s : S) :=
  x.cursor + match x.flags with
    | none => 0
    | some g => if g (activeLane s) then 1 else 0

theorem tickRows (x : Scanner) (p : Q1.Progress.Ports) (o : ScanRead) (s : S)
    (near : x.cursor < 8) : rowCount x s ≤ rowCount (x.tick p o) s := by
  by_cases left : x.exited = true
  · simp [Scanner.tick,left]
  rw [Scanner.tick,ite_eq_right left,dite_eq_left near]
  cases eq : x.flags with
  | none =>
    simp [rowCount,Scanner.observe,eq]
  | some g =>
    cases h : g (activeLane s) <;> simp [rowCount,Scanner.visit,eq,h]

theorem scanAt (hit : u.site i = .scan d) :
    board u d (i+1) = (board u d i).tick ((u.state i).ports d) (scanRead (u.values i) d) := by
  unfold board
  have f := frame (u.reached i) (u.step i)
  rw [f.board,ite_eq_left (show (u.offer i).site = .scan d from hit)]
  rfl

theorem ranked (vote : RangeVote u d s r i m) :
    rowCount (board u d i) s = r.val ∧ rowCount (board u d (i+1)) s = r.val + 1 := by
  obtain ⟨hit,idx,_,kind⟩ := vote
  have near : (board u d i).cursor < 8 := idx.symm ▸ r.isLt
  have alive : (board u d i).exited = false := by
    apply Bool.eq_false_iff.mpr
    intro left
    rcases kind with ⟨ask,_⟩|⟨ask,_⟩ <;>
      simp [hit,World.asks,show ((u.state i).scan d).exited = true from left] at ask
  have tag : (⟨(board u d i).cursor,near⟩ : R) = r := Fin.ext idx
  rw [scanAt hit,Scanner.tick,ite_eq_right (by simp [alive]),dite_eq_left near,tag]
  cases eq : (board u d i).flags with
  | none =>
    rcases kind with ⟨_,yes,off⟩|⟨ask,_⟩
    · simp [rowCount,Scanner.observe,idx,eq,scanRead,yes,off]
    · simp [World.asks,hit,← show board u d i = (u.state i).scan d from rfl,alive,near,eq] at ask
  | some g =>
    have no : g (activeLane s) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      rcases kind with ⟨ask,_⟩|⟨ask,_⟩ <;>
        simp [World.asks,hit,← show board u d i = (u.state i).scan d from rfl,alive,near,eq,yes] at ask
    simp [rowCount,Scanner.visit,idx,eq,no]

theorem inRound (each : Since u d i n) (first : i ≤ j) (last : j ≤ k) (cap : k ≤ n) (s : S) :
    rowCount (board u d j) s ≤ rowCount (board u d k) s := by
  induction last with
  | refl => exact Nat.le_refl _
  | @step k ge ih =>
    refine Nat.le_trans (ih (by omega)) ?_
    by_cases hit : u.site k = .scan d
    · rw [scanAt hit]
      exact tickRows _ _ _ _ (each k (Nat.le_trans first ge) cap hit)
    · have eq := (frame (u.reached k) (u.step k)).scanOff (d := d) hit
      rw [board,board,eq]
      exact Nat.le_refl _

theorem oneVisit (x : RangeVote u d s r i m) (round : Since u d i n)
    (y : RangeVote u d s r j f) (small : j < n) : j ≤ i := by
  apply Nat.le_of_not_gt
  intro less
  have following := inRound round (Nat.le_succ i) (show i+1 ≤ j from less) (Nat.le_of_lt small) s
  rw [(ranked x).2,(ranked y).1] at following
  omega

#assert_proof_axioms tickRows
#assert_proof_axioms scanAt
#assert_proof_axioms ranked
#assert_proof_axioms inRound
#assert_proof_axioms oneVisit
end Q1.Progress.Native.Joint
