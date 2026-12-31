import O1Decode
import ProgressEvaluate

/-! Eager, executable observation of an actual offer stream.
The state and marks agree at each clock, including failed and foreign offers. -/
namespace Q1.Progress.Output

structure Snapshot where
  state : World
  marks : List Mark

def sample (a : Input) (d : D) (r : R) (offer : Nat → Attempt) (n : Nat) : Snapshot :=
  (List.range n).foldl (fun y i =>
    let o := offer i
    let x := y.state
    let z := x.values a o
    let ev := (x.endp d r).event a d r (x.tails d) (o.site.port z d r)
    ⟨Evaluate.advance a x o.site z, y.marks ++ (stamp i ev).toList⟩)
    ⟨World.initial a,[]⟩

variable {a : Input} {u : Run a} {B : Launch} {v : Pair.Trace B}

theorem sample_eq (cold : u.state 0 = World.initial a) (d r n) :
    sample a d r u.offer n = ⟨u.state n,log u d r n⟩ := by
  induction n with
  | zero => rw [cold]; rfl
  | succ n ih =>
    unfold sample at ih ⊢
    rw [List.range_succ,List.foldl_append,ih,append]
    have good := u.sound (n+1)
    rw [u.next] at good
    simp only [List.foldl_cons,List.foldl_nil]
    rw [u.next, ← Evaluate.advance_eq good]
    rfl

def Snapshot.entries (x : Snapshot) (d : D) (r : R) :=
  x.marks.take (x.state.endp d r).window.done

theorem sample_ledger (cold : u.state 0 = World.initial a) (d r n) :
    (sample a d r u.offer n).entries d r = ledger u d r n := by
  rw [sample_eq cold]; rfl

#assert_proof_axioms sample_eq
#assert_proof_axioms sample_ledger
end Q1.Progress.Output
