import AHContinue

/-! A continuation restricted to current values has less freedom.
After a divergent vote it needs an unretired row whose flags have
not been taken. Previous true retirement bits cannot become false. -/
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

def position (b : Scanner) := 2*b.cursor + if b.flags.isSome then 1 else 0

def Available (b : Scanner) (p : Ports) :=
  Good b ∨ ∃ r : R, position b ≤ 2*r.val ∧ (p r).retired = false

theorem Available.viable (h : Available b p) : Viable b := by
  rcases h with good | ⟨r,le,_⟩
  · exact .inl (.inl good)
  cases held : b.flags with
  | none =>
    simp only [position,held,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at le
    exact .inl (.inr ⟨by omega,held⟩)
  | some f =>
    simp [position,held] at le
    exact .inr (by omega)

theorem position_tick (live : b.exited = false) (room : b.cursor < 8) (p o) :
    position (b.tick p o) = position b + 1 := by
  cases held : b.flags <;>
    simp [position,Scanner.tick,live,room,held,Scanner.visit,Scanner.observe] <;> omega

theorem beforeUniform (room : b.cursor < 8) (held : b.flags = none)
    (stopped : (p ⟨b.cursor,room⟩).retired = true)
    (good : Compatible (b.observe p (Q1.Progress.latest p) ⟨b.cursor,room⟩)) : Compatible b := by
  intro s blank _ l
  have yes := good s blank (by
    intro f eq
    obtain rfl := Option.some.inj eq
    simp [Q1.Progress.latest,stopped]) l
  exact ⟨yes.1,by simp [held]⟩

theorem currentBefore (h : Available (b.tick p (Q1.Progress.latest p)) p)
    (bound : b.cursor ≤ 8) (flags : PossibleFlags b)
    (closeOk : b.exited = false → b.cursor = 8 →
      ∀ s, b.sample (activeLane s) = none → b.empty = true) : Available b p := by
  cases live : b.exited with
  | true => exact .inl (.inl live)
  | false =>
    by_cases room : b.cursor < 8
    · rcases h with good | ⟨r,le,ok⟩
      · simp only [Scanner.tick,live,Bool.false_eq_true,↓reduceIte,room] at good
        cases held : b.flags with
        | some f =>
          rw [held] at good
          rcases good with stop | agree
          · exact (Bool.false_ne_true (live.symm.trans stop)).elim
          exact .inl (.inr (lastRow held agree))
        | none =>
          rw [held] at good
          rcases good with stop | agree
          · exact (Bool.false_ne_true (live.symm.trans stop)).elim
          cases done : (p ⟨b.cursor,room⟩).retired with
          | true => exact .inl (.inr (beforeUniform room held done agree))
          | false => exact .inr ⟨⟨_,room⟩,by simp [position,held],done⟩
      rw [position_tick live room] at le
      exact .inr ⟨r,by omega,ok⟩
    have full : b.cursor = 8 := by omega
    left; right
    intro s blank _ l
    exact ⟨(Scanner.empty_iff b).mp (closeOk live full s blank) l,
      fun f eq => (room (flags f eq)).elim⟩

theorem earlierPorts {p' : Ports} (h : Available b p') (grow : ∀ r, (p r).Grows (p' r)) :
    Available b p := by
  rcases h with good | ⟨r,le,ok⟩
  · exact .inl good
  refine .inr ⟨r,le,?_⟩
  cases stop : (p r).retired with
  | false => rfl
  | true => exact (Bool.false_ne_true (ok.symm.trans ((grow r).retired stop))).elim

def ReadyAt (u : Run a) (d : D) (i : Nat) := Available (board u d i) ((u.state i).ports d)

theorem freshBefore (init : u.state 0 = World.initial a) (ok : ReadAt u d i)
    (now : u.values i = current (u.cut i)) (after : ReadyAt u d (i+1)) : ReadyAt u d i := by
  have samePorts : Available (board u d (i+1)) ((u.state i).ports d) :=
    earlierPorts after (fun r => (u.grows (Nat.le_succ i)).port d r)
  unfold board at samePorts
  by_cases site : u.site i = .scan d
  · rw [Extra.scanStep d i site,now,scanCurrent] at samePorts
    exact currentBefore samePorts (((u.sound i).scan d).columns 0).cursorBound
      (possible u d init i) (ok.exit site)
  rw [Extra.scanFrame d i site] at samePorts
  exact samePorts

theorem freshNecessary (init : u.state 0 = World.initial a) (le : n ≤ i) (ok : Reads u d i)
    (now : FreshAfter u n) (endAt : ReadyAt u d i) : ReadyAt u d n := by
  induction le with
  | refl => exact endAt
  | @step j lo ih =>
    exact ih (fun k lt => ok k (by omega))
      (freshBefore init (ok _ (Nat.lt_succ_self _)) (now _ lo) endAt)

#assert_proof_axioms currentBefore
#assert_proof_axioms freshNecessary
end Recovery
end Q1.Progress.CreditBridge.Lift
