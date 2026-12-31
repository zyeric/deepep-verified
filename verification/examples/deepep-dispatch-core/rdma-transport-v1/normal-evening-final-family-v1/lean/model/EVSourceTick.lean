import EVSourceClock

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat} {a b : Carrier z p} {i j : Event p}

namespace SourceTick
local notation "guard0" => Join.guarded u h.cold p n
local notation "code0" => added z p guard0 H

open CommVerify.DeepEP.Normal (Q)
variable {q : Q} {h0 : q.Valid} (t : Q.Plan h0)

def width (q : Q) := 2*q.tails.length+5*q.n+10

def level (a : Q.Ev q) := (t.clock a).1 * width q + (t.clock a).2

theorem bound (a : Q.Ev q) : (t.clock a).2 < width q := by
  cases a <;> simp only [Q.Plan.clock,width] <;> omega

theorem numeric {a b : Q.Ev q} (edge : t.lt a b) :
    level t a < level t b := by
  rcases edge with edge|⟨eq,lt⟩
  · have m := Nat.mul_le_mul_right (width q) (Nat.succ_le_of_lt edge)
    rw [Nat.succ_mul] at m
    have := bound t a
    unfold level
    omega
  unfold level
  rw [eq]
  exact Nat.add_lt_add_left lt _

/-- Consecutive *occupied* ranks, allowing holes and several events at one rank.
    Each pair is a comparison of actual Q.Ev, including initializations. -/
def Next (a b : Q.Ev q) :=
  t.lt a b ∧ ¬ ∃ mid : Q.Ev q, t.lt a mid ∧ t.lt mid b

theorem viaNext {rel : Q.Ev q → Q.Ev q → Prop}
    (tr : ∀ a b c, rel a b → rel b c → rel a c)
    (direct : ∀ a b, Next t a b → rel a b) :
    ∀ i j, t.lt i j → rel i j := by
  suffices step : ∀ n : Nat, ∀ a b, t.lt a b → level t b - level t a = n → rel a b
    from fun i j h => step _ i j h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b before dist
    by_cases middle : ∃ m, t.lt a m ∧ t.lt m b
    · obtain ⟨m,l,r⟩ := middle
      have := numeric t l
      have := numeric t r
      exact tr a m b (ih (level t m - level t a) (by omega) a m l rfl)
        (ih (level t b - level t m) (by omega) m b r rfl)
    exact direct a b ⟨before,middle⟩

theorem intrinsic (a b : Q.Ev q) :
    (∀ rel : Q.Ev q → Q.Ev q → Prop,
      (∀ i j k, rel i j → rel j k → rel i k) →
      (∀ i j, Next t i j → rel i j) → rel a b) ↔ t.lt a b := by
  exact ⟨fun all => all t.lt (fun _ _ _ => t.trans) (fun _ _ e => e.1),
    fun e _ tr base => viaNext t tr base _ _ e⟩

#assert_proof_axioms bound
#assert_proof_axioms numeric
#assert_proof_axioms viaNext
#assert_proof_axioms intrinsic
#print axioms viaNext
end SourceTick
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
