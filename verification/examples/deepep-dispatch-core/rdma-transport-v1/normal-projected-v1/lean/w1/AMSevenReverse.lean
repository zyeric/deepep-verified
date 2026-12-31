import AMHostReverse
import AMSevenReuse

/-! A physical store of the fifth ticket precedes the first ticket's
host sample. On the logical timeline this goes back across the actual
reuse of slot zero. No choice of deposit times can restore the edge. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open _root_.W2.Stream (Posting emit fetch)
open Entrance Independent
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

theorem sevenReverse :
    ∃ m, ∃ h : Q1.Progress.Evening.Provider good m, ∃ first : First good m,
      let z := W2.Rise.model Independent.payload fits h first.1
      Endpoint z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ x y, Reuse.Ticket m 0 2 18 x ∧ Reuse.Ticket m 4 6 26 y ∧
        x.last < y.issue.start ∧ y.last < m ∧
        ∀ p : Posting good, ∀ f g, NeverTimed z p (emit p y f) (fetch p x g) := by
  obtain ⟨m,h,first,main,accept,answer,x,y,old,new,_,_⟩ := Reuse.sevenReuse
  have owner := old.owner.trans new.owner.symm
  have gap : x.issue.j + 4 = y.issue.j := by rw [old.index,new.index]
  have early := x.reuse y.issue owner (by omega) (by omega)
  exact ⟨m,h,first,main,accept,answer,x,y,old,new,early,new.before,
    fun p f g => neverOutput main p y x f g (Nat.lt_trans early y.after)⟩

#assert_proof_axioms sevenReverse
#print axioms sevenReverse
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
