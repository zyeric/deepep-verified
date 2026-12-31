import AMDepCases
import NWClients

/-! Genuine seven-ticket instantiation. A single completed ticket,
one fixed observer table and the same concrete 26 cell serve both
presentations and every deletion. Only cause changes across the
canonical witnesses. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
open CommVerify.DeepEP.Normal (F Use XWord)
open CommVerify.EventGraph (Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Ended take emit)
open Entrance Independent
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

structure Sample (e : Ended v) : Prop where
  all : ∀ (t : Use) (w : XWord) (f : F),
    Tests u cold p (links u cold p) e t w f ∧ Tests u cold p (flow u cold p) e t w f
  index : Broken u cold p (flow u cold p) e (.idx 0) 7 (.x 7)
    (take p e (.idx 0)) (emit p e (.x 7))
  redundant : Removable u cold p (flow u cold p) (take p e (.x 7)) (emit p e (.x 7))
  shorter : ¬ essential u cold p (take p e (.x 7)) (emit p e (.x 7)) ∧
    Chain (essential u cold p) (take p e (.x 7)) (emit p e (.x 7))
  full : ∀ X, Consistent (ordered (program sch) (essential u cold p)) X ↔
    Consistent (ordered (program sch) (flow u cold p)) X
  cuts : ∀ k, SameOn u cold p (essential u cold p) (_root_.W2.Stream.byCut sch k)
  path : LocalRun u cold (essential u cold p) (least sch (essential u cold p)) ∧
    Paths u cold (essential u cold p) (least sch (essential u cold p)) ∧
    FamilyAt u cold (essential u cold p) (least sch (essential u cold p))

theorem sample (e : Ended v) : Sample u cold p e := by
  have g := generates u cold p
  have sub := included u cold p
  obtain ⟨run,data,family,_⟩ := leastRun u cold g (chronological u cold p sub)
  have trial := (both u cold p e (.idx 0) 7 (.x 7)).2
  exact ⟨both u cold p e,trial.operand (by intro a eq; cases eq),trial.shortcut,
    indirect u cold p e 7 (.x 7),(global_iff u cold p sub).mpr (fun _ _ h => h),
    (allCuts_iff u cold p sub).mpr g,run,data,family⟩

theorem sevenDeps :
    ∃ m, ∃ h : Q1.Progress.Evening.Provider good m, ∃ first : First good m,
      let z := W2.Rise.model Independent.payload fits h first.1
      Endpoint z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∀ p : Posting good, ∃ j,
        (∀ R : Event p → Event p → Prop,
          let X := least (_root_.W2.Stream.trace Independent.payload.bytes h.cold p) R
          Cell X = Visible z ∧ Cell X m = specification Independent.payload ∧
            Cell X m 0 1 0 6 j (.x 7) 26) ∧
        ∃ e : Ended good, e.last < m ∧ e.issue.d = 0 ∧ e.issue.r = 1 ∧
          e.issue.item.key Independent.B = (0,6) ∧ e.dest = (0,1,j) ∧
          Sample Independent.payload h.cold p e := by
  obtain ⟨m,h,first,main,accept,_,hit,_,all⟩ := Examples.seven
  refine ⟨m,h,first,main,accept,hit,?_⟩
  intro p
  have span := _root_.W2.Stream.spans Independent.payload.bytes h.cold p
  have same := (main.data.trace p _ span.consistent).2
  have full := (congrFun same m).trans (((main.data.computed m).2.2.2 first.1).1)
  have check := (_root_.W2.Stream.allCuts Independent.payload.bytes h.cold p).2.1 m
  obtain ⟨_,⟨j,field⟩,_⟩ := all m (Nat.le_refl _) p _ check
  refine ⟨j,fun _ => ⟨same,full,field⟩,?_⟩
  obtain ⟨e,inside,d,r,key,dest,_⟩ := field
  exact ⟨e,inside,d,r,key,dest,sample Independent.payload h.cold p e⟩

#assert_proof_axioms sample
#assert_proof_axioms sevenDeps
#print axioms sevenDeps
end Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
