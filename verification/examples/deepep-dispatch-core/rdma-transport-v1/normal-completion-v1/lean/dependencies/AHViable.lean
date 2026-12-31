import CreditTimeline

/-! Can this already recorded scanner cut still be continued to an
exact completed trace? A remaining row whose flags have not yet been
read can reconcile a divergent partial sample. A saved last-row flag
cannot be retroactively changed. -/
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

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)


namespace Recovery
variable {b : Scanner} {p : Ports} {o : ScanRead}

def Good (b : Scanner) := b.exited = true ∨ Compatible b

def Free (b : Scanner) := b.cursor < 8 ∧ b.flags = none

def Near (b : Scanner) := Good b ∨ Free b

def Viable (b : Scanner) := Near b ∨ b.cursor + 1 < 8

theorem canClose (h : Viable b) (valid : PossibleFlags b) (live : b.exited = false)
    (full : b.cursor = 8) (s : S) (blank : b.sample (activeLane s) = none) :
    b.empty = true := by
  rcases h with (((stop|ok)|free)|room)
  · exact (Bool.false_ne_true (live.symm.trans stop)).elim
  · apply (Scanner.empty_iff b).mpr
    exact fun l => (ok s blank (fun f held => (Nat.not_lt_of_ge (Nat.le_of_eq full.symm)
      (valid f held)).elim) l).1
  · have := free.1; omega
  · omega

theorem lastRow {r : R} {f : L → Bool} (held : b.flags = some f)
    (ok : Compatible (b.visit p o r f)) : Compatible b := by
  intro s blank skip l
  have on := skip f held
  have empty : (b.visit p o r f).sample (activeLane s) = none := by
    simp [Scanner.visit,on,blank]
  have clear := (ok s empty (by simp [Scanner.visit]) l).1
  cases hit : f l with
  | false => simp [Scanner.visit,hit] at clear
  | true =>
    refine ⟨by simpa [Scanner.visit,hit] using clear,?_⟩
    intro g eq
    obtain rfl := Option.some.inj (eq.symm.trans held)
    exact hit

theorem backward (ok : Viable (b.tick p o)) (bound : b.cursor ≤ 8) (flags : PossibleFlags b)
    (closeOk : b.exited = false → b.cursor = 8 →
      ∀ s, b.sample (activeLane s) = none → b.empty = true) : Viable b := by
  cases stop : b.exited with
  | true => exact .inl (.inl (.inl stop))
  | false =>
    by_cases room : b.cursor < 8
    · cases held : b.flags with
      | none => exact .inl (.inr ⟨room,held⟩)
      | some f =>
        simp only [Scanner.tick,stop,Bool.false_eq_true,↓reduceIte,room,held] at ok
        rcases ok with (((ended|aligned)|free)|more)
        · exact (Bool.false_ne_true (stop.symm.trans ended)).elim
        · exact .inl (.inl (.inr (lastRow held aligned)))
        · exact .inr free.1
        · exact .inr (Nat.lt_of_succ_lt more)
    · have full : b.cursor = 8 := by omega
      left; left; right
      intro s blank _ l
      refine ⟨(Scanner.empty_iff b).mp (closeOk stop full s blank) l,?_⟩
      intro f eq
      exact (room (flags f eq)).elim

theorem before (init : u.state 0 = World.initial a) (ok : ReadAt u d i)
    (after : Viable (board u d (i+1))) : Viable (board u d i) := by
  by_cases loc : u.site i = .scan d
  · unfold board at after
    rw [Extra.scanStep d i loc] at after
    exact backward after (((u.sound i).scan d).columns 0).cursorBound
      (possible u d init i) (ok.exit loc)
  unfold board at after
  rw [Extra.scanFrame d i loc] at after
  exact after

theorem necessary (init : u.state 0 = World.initial a) (le : n ≤ i) (ok : Reads u d i)
    (endAt : Viable (board u d i)) : Viable (board u d n) := by
  induction le with
  | refl => exact endAt
  | @step j _ ih =>
    exact ih (fun k lt => ok k (by omega)) (before init (ok _ (Nat.lt_succ_self _)) endAt)

theorem required (h : Coupled u c d i t fs) (le : n ≤ i) (complete : Complete a (u.cut i)) :
    Viable (board u d n) := necessary h.init le h.reads (.inl (.inl (.inl (complete.exited d))))

#assert_proof_axioms backward
#assert_proof_axioms required
end Recovery
end Q1.Progress.CreditBridge.Lift
