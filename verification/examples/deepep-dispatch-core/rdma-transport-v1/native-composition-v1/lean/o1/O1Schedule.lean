import O1All

/-! An efficient finite consumer of the B checkpoint's alternating
offer sequence. Equality with that trace is proved in the native client. -/
namespace Q1.Progress.Output.All

def byTurn (B : Launch) (c : D) :=
  let order := (roster (B.slice c)).toArray
  fun i : Nat =>
    if i%2 = c.val then fresh ((order[(i/2)%order.size]?).getD .idle)
    else fresh .idle

theorem cycle_eq (B : Launch) (c : D) (i : Nat) :
    byTurn B c i = if i%2 = c.val then fresh (cycle (roster (B.slice c)) .idle (i/2))
      else fresh .idle := by
  simp [byTurn,cycle]

def evaluate (B : Launch) (c : D) (n : Nat) :=
  collect (B.slice c) (byTurn B c) n

variable {B : Launch} {v : Pair.Trace B} {n : Nat}

def UsesTurns (v : Pair.Trace B) := ∀ c, (v.channel c).offer = byTurn B c

theorem snapshot (cold : v.state 0 = Pair.initial B) (seq : UsesTurns v) (c d r n) :
    (evaluate B c n).queue d r = observe v c d r n := by
  rw [evaluate,← seq,queue_eq (congrFun cold _),observe]

theorem final (cold : v.state 0 = Pair.initial B) (seq : UsesTurns v)
    (ok : ∀ c, ((evaluate B c n).queue 0 0).ready (B.slice c) = true) :
    Done v n ∧ ∀ d r, Result v d r n := by
  have good (c) := ok c
  simp only [snapshot cold seq] at good
  exact ⟨(observedComplete cold 0 0 n).mp good,exactSample cold 0 0 n good⟩

#assert_proof_axioms snapshot
#assert_proof_axioms final
end Q1.Progress.Output.All
