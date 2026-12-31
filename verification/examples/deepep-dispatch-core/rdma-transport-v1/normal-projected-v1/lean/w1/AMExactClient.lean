import AMExactGraph
import AMSevenReverse

/-! An exact cause projection exists without calendars. On the same
fixed seven-ticket graph a single calendar already prevents exactness.
The greatest compatible subrelation still realizes all ByRead clocks
and the entire table in one execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open _root_.W2.Stream (Event Posting Issue Ended emit fetch)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

section
variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {i j : Event p}

theorem Channel.NeverTimed.full_iff (bad : NeverTimed z p i j) (fixed0 : OnGraph z)
    (C : (Issue v → Nat) → Prop) :
    (∃ X, Joint z p C X ∧ Realizes z p z.source.g.x.cause X) ↔ ¬ ∃ t, C t := by
  rw [fullDevice_iff fixed0]
  obtain ⟨e,f,a,b,edge⟩ := bad.edge
  exact ⟨fun sat ne => bad.forbidden C ne (sat.2 _ _ _ _ a b edge),
    fun none => ⟨fun t hit => (none ⟨t,hit⟩).elim,
      fun _ _ _ _ _ _ _ t hit => (none ⟨t,hit⟩).elim⟩⟩
end

namespace Seven
open Independent
local notation "shared0" => Independent.payload

theorem projectedClient :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model shared0 fits h first.1
      ExactGraph z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ x y, Reuse.Ticket m 0 2 18 x ∧ Reuse.Ticket m 4 6 26 y ∧
        x.last < y.issue.start ∧ y.last < m ∧
        ∀ p : Posting good,
          let C := fun _ : Issue good → Nat => False
          let X := greatest z p C
          let Y := greatest z p (ByRead p)
          let i := emit p y (.x 7)
          let j := fetch p x (.x 7)
          Joint z p C X ∧ Realizes z p z.source.g.x.cause X ∧ Queries m X ∧
          Joint z p (ByRead p) Y ∧ Queries m Y ∧ Cell X = Cell Y ∧
          X.cause i j ∧ ¬ Y.cause i j ∧
          (∀ t k, Channel.Carries z p X t k ∧ Channel.Carries z p Y t k) ∧
          (∀ D, (∃ Z, Joint z p D Z ∧ Realizes z p z.source.g.x.cause Z) ↔ ¬ ∃ t, D t) ∧
          ∀ R D, Delivers z p D R → ¬ AllDevice z p R := by
  obtain ⟨m,h,first,main,accept,answer,x,y,old,new,early,late,bad⟩ := sevenReverse
  have full := exactGraph main
  refine ⟨m,h,first,full,accept,answer,x,y,old,new,early,late,?_⟩
  intro p C X Y i j
  have l := (full.unrestricted p).1
  have r := (full.greatest p (ByRead p) (fun _ a => a)).1
  have loss := bad p (.x 7) (.x 7)
  obtain ⟨e,f,a,b,cause⟩ := loss.edge
  have left := (full.unrestricted p).2
  refine ⟨l,left,queries main l.running.table,r,queries main r.running.table,
    l.running.table.trans r.running.table.symm,(left _ _ e f a b).mpr cause,?_,
    fun t k => ⟨(carries_iff t full.fixed).mpr l.forward k,
      (carries_iff t full.fixed).mpr r.forward k⟩,loss.full_iff full.fixed,?_⟩
  · intro edge
    exact loss.read (((full.greatest p (ByRead p) (fun _ a => a)).2 i j e f a b).1.mp edge).2
  intro R D sent all
  exact ((full.universal p D R sent).1.mp all) ⟨y.issue⟩

#assert_proof_axioms projectedClient
#print axioms projectedClient
end Seven
#assert_proof_axioms Channel.NeverTimed.full_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
