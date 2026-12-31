import ProgressHistory
import ProgressLayout

/-! One global clock for both channels. The accounting covers counts and
actual control events. Output bytes and order remain separate obligations. -/
namespace Q1.Progress.Pair
variable {a : Launch}

def wanted (a : Launch) (d : D) (r : R) (s : S) :=
  ((a.packets d s).filter (fun p => p.mask.testBit r.val)).length

namespace Trace
variable (u : Trace a)

structure Finished (n : Nat) : Prop where
  nonempty : 0 < n
  replay : CommVerify.replay (tick a) ((List.range n).map u.offer) (initial a) = some (u.state n)
  complete : ∀ c, Complete (a.slice c) ((u.channel c).cut n)
  accounts : ∀ c d r, (u.channel c).Account d r n
  drained : ∀ c d s, ((u.state n c).wire d s).data = [] ∧
    ((u.state n c).wire d s).grants = [] ∧ (((u.state n c).tx s).lane d).held = none
  inputs : ∀ d s, (u.state n 0).tails d s + (u.state n 1).tails d s = (a.packets d s).length
  returned : ∀ d r, ((u.state n 0).ports d r).head + ((u.state n 1).ports d r).head =
    wanted a d r 0 + wanted a d r 1
  stays : ∀ j, n ≤ j → u.state j = u.state n

theorem actualFinish (init : u.state 0 = initial a) (fair : u.Fair) :
    ∃ n, u.Finished n := by
  obtain ⟨n,done,remains⟩ := u.remains fair
  have start (c) : (u.channel c).state 0 = World.initial (a.slice c) := congrFun init c
  refine ⟨n,?_,init ▸ u.replay n,done,?_,?_,?_,?_,remains⟩
  · apply Nat.pos_of_ne_zero
    rintro rfl
    have end0 := (done 0).exited 0
    rw [init] at end0
    exact Bool.false_ne_true end0
  · exact fun c d r => (u.channel c).account (start c) d r ((done c).retired d r)
  · exact fun c d s => World.drained ((u.channel c).sound n) (done c) d s
  · intro d s
    have h (c) : (u.state n c).tails d s = (a.slice c).total d s := ((done c).links d s).2.2.1
    rw [h 0,h 1,a.total]
  · intro d r
    have h (c) : ((u.state n c).ports d r).head =
        (a.slice c).rowCount d r 0 + (a.slice c).rowCount d r 1 :=
      ((done c).windows d r).2.2.trans ((a.slice c).rows_eq d r)
    rw [h 0,h 1,wanted,wanted,← a.readerCount,← a.readerCount]
    omega

end Trace

/-- Direct client. No replay list, output, fairness or liveness argument
is needed for this particular schedule. -/
theorem runLaunch (a : Launch) : (client a).Fair ∧ ∃ n, (client a).Finished n :=
  ⟨fair .initial,(client a).actualFinish rfl (fair .initial)⟩

#assert_proof_axioms Trace.actualFinish
#assert_proof_axioms runLaunch
end Q1.Progress.Pair
