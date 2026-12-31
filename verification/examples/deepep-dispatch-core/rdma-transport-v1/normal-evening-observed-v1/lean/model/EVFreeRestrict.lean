import EVFreeSwitch

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open EveningC (readOf Read)
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

variable {E A : Type} {P : Program E A Nat} {X T : Execution E Nat} {S : E → Prop}


theorem switchedCut (law : Switched P X T S) {L : E → Prop}
    (past : _root_.W2.Mask.Past X L) (back : _root_.W2.Mask.Backed P X L) :
    _root_.W2.Mask.Past T L ∧ Consistent (_root_.W2.Mask.program P L) (_root_.W2.Mask.execution T L) := by
  refine ⟨?_,(_root_.W2.Mask.exactRestriction law.ok).mpr ?_⟩
  · intro a b e top
    rw [law.order] at e
    exact past a b e.1 top
  intro r live rd
  by_cases yes : S r
  · exact past _ _ (law.before r yes).2.1 (back r live rd)
  rw [(law.other r yes).1]
  exact back r live rd

theorem switchedRF (law : Switched P X T S) (r : E) :
    T.readsFrom r = X.readsFrom r ↔ ¬ S r := by
  exact ⟨fun eq yes => (law.before r yes).1.diff eq,fun off => (law.other r off).1⟩

theorem switchedSource (law : Switched P X T S) {r out : E}
    (rf : X.readsFrom r = out) (earlier : X.cause out r) :
    T.cause out r ↔ ¬ S r := by
  rw [law.order]
  exact ⟨fun hit yes => (hit.2 yes).1 rf.symm,fun off => ⟨earlier,fun yes => (off yes).elim⟩⟩

theorem switchedRead (law : Switched P X T S) {r out : E} {num : Nat}
    (old : Read P X r out num) :
    Read P T r out num ↔ ¬ S r := by
  constructor
  · intro hit
    exact (switchedSource law old.source old.earlier).mp hit.earlier
  intro off
  obtain ⟨rf,val⟩ := law.other r off
  exact readOf law.ok old.read ((switchedSource law old.source old.earlier).mpr off)
    (rf.trans old.source) (val.trans old.loaded)

theorem switchedZero (law : Switched P X T S) {r : E} (yes : S r) :
    ∃ w, P.initializes w ∧ w ≠ X.readsFrom r ∧ Read P T r w 0 :=
  ⟨_,(law.before r yes).1.initial,(law.before r yes).1.diff,(law.before r yes).2.2⟩

#assert_proof_axioms switchedCut
#assert_proof_axioms switchedRF
#assert_proof_axioms switchedSource
#assert_proof_axioms switchedRead
#assert_proof_axioms switchedZero
#print axioms switchedZero
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
