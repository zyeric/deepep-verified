import AMSep
import NWClients

/-! The seven-token client exposes the limit of same-address ordering
alone. In this test an output fetch can even precede its peer deposit
in cause. The separate Wrap test retains the cross-cell data dependencies. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Access)
open Entrance Independent
open _root_.W2.Stream (Posting Ended Place deposit fetch date)
open EveningC.SerialCut (program execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

def isPeer : Place → Prop
  | .inr (.inr (.inl _)) => True
  | _ => False

theorem localSeparation {B : Launch} {v : Pair.Trace B}
    (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (e : Ended v) (f : F) :
    let s := _root_.W2.Stream.trace u.bytes cold p
    SplitAt s (localOrder (program s)) (prune (program s) isPeer (execution s))
      (promote (program s) isPeer (execution s))
      (deposit p (p.done e) f) (fetch p e f) (p.tick e.issue) e.last := by
  let s := _root_.W2.Stream.trace u.bytes cold p
  have early : date s (deposit p (p.done e) f) (p.tick e.issue) := by
    refine ⟨?_,?_⟩
    · change Access.write ≠ .other
      decide
    change 2 * p.tick e.issue / 2 = p.tick e.issue
    omega
  have late : date s (fetch p e f) e.last := by
    refine ⟨?_,?_⟩
    · change Access.read ≠ .other
      decide
    change 2 * e.last / 2 = e.last
    omega
  exact separate (_root_.W2.Stream.spans u.bytes cold p)
    (local_keep (program s) isPeer) early late (p.prior e) trivial (fun h => h)

theorem sevenSep :
    ∃ m, ∃ h : Q1.Progress.Evening.Provider good m, ∃ first : First good m,
      let z := W2.Rise.model Independent.payload fits h first.1
      Endpoint z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∀ p : Posting good,
        let s := _root_.W2.Stream.trace Independent.payload.bytes h.cold p
        let Y := prune (program s) isPeer (execution s)
        let Z := promote (program s) isPeer (execution s)
        Cell Y = Visible z ∧ Cell Z = Visible z ∧
        Cell Y m = specification Independent.payload ∧
        Cell Z m = specification Independent.payload ∧
        ∃ j, Cell Y m 0 1 0 6 j (.x 7) 26 ∧ Cell Z m 0 1 0 6 j (.x 7) 26 ∧
          ∃ e : Ended good, e.last < m ∧ e.issue.d = 0 ∧ e.issue.r = 1 ∧
            e.issue.item.key B = (0,6) ∧ e.dest = (0,1,j) ∧
            SplitAt s (localOrder (program s)) Y Z
              (deposit p (p.done e) (.x 7)) (fetch p e (.x 7)) (p.tick e.issue) e.last := by
  obtain ⟨m,h,first,main,accept,_,hit,_,all⟩ := Examples.seven
  refine ⟨m,h,first,main,accept,hit,?_⟩
  intro p
  have ok := _root_.W2.Stream.spans Independent.payload.bytes h.cold p
  have same := (main.data.trace p _ ok.consistent).2
  have full := (congrFun same m).trans (((main.data.computed m).2.2.2 first.1).1)
  have check := (_root_.W2.Stream.allCuts Independent.payload.bytes h.cold p).2.1 m
  obtain ⟨_,⟨j,field⟩,_⟩ := all m (Nat.le_refl _) p _ check
  refine ⟨same,same,full,full,j,field,field,?_⟩
  obtain ⟨e,inside,d,r,key,dest,_⟩ := field
  exact ⟨e,inside,d,r,key,dest,localSeparation Independent.payload h.cold p e (.x 7)⟩

#assert_proof_axioms localSeparation
#assert_proof_axioms sevenSep
#print axioms sevenSep
end Q1.Progress.Output.Dispatch.Late.Night.AM
