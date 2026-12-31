import AMClosure
import AMTraceBasis
import AMAdjacent
import AMFlow

/-! There are two ways to justify the causal family. In a supplied
execution check its additional causes, or restrict the PO so that all
consistent executions must have the family. Both suffice without ordering
unrelated accesses inside a single control tick. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Consistent Execution)
open _root_.W2.Stream (Event Posting byCut active date)
open _root_.W2.Mask (Family)
open EveningC.SerialCut (program execution prior)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

def links (i j : Event p) := basis (program sch) i j ∨ Depends p i j

def acrossTick (i j : Event p) :=
  active sch i ∧ active sch j ∧ stamp sch i < stamp sch j

def guarded (i j : Event p) := links u cold p i j ∨ acrossTick u cold p i j

theorem linksSub : ∀ i j, links u cold p i j → prior sch i j :=
  fun _ _ h => h.elim (fun a => a.1.1) (depTime u cold p)

theorem guardedSub : ∀ i j, guarded u cold p i j → prior sch i j := by
  rintro i j (h | ⟨_,_,t⟩)
  · exact linksSub u cold p i j h
  unfold stamp at t
  exact .inl (by omega)

theorem guardedAcross : Across sch (guarded u cold p) :=
  fun _ _ a b lt => .edge (.inr ⟨a,b,lt⟩)

def Generates (R : Event p → Event p → Prop) :=
  ∀ i j, links u cold p i j → Chain R i j

theorem linksGenerate : Generates u cold p (links u cold p) :=
  fun _ _ h => .edge h

theorem guardedGenerate : Generates u cold p (guarded u cold p) :=
  fun _ _ h => .edge (.inl h)

variable {p} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}

theorem generated (g : Generates u cold p R) : Covers (program sch) (Chain R) := by
  intro i j edge
  have path := basis_closes (Clocked.serial sch) (trace_ranked u.bytes cold p) i j edge
  clear edge
  induction path with
  | edge e => exact g _ _ (.inl e)
  | join _ _ l r => exact .join l r

theorem paths (g : Generates u cold p R) (ok : Consistent (ordered (program sch) R) X) :
    LocalRun u cold R X ∧ Paths u cold R X := by
  apply projected u cold ok
  rintro i j (e|d)
  · exact (generated u cold g i j e).causal ok
  exact (g _ _ (.inr d)).causal ok

theorem generatedCut {k : Nat} (direct : ∀ i j, links u cold p i j → R i j)
    (ok : Consistent (maskP (ordered (program sch) R) (byCut sch k)) X) :
    FixedReads (maskP (ordered (program sch) R) (byCut sch k)) sch X ∧
    ∀ e : _root_.W2.Stream.Ended v, e.last < k → ∀ t w f,
      Path u p (maskP (ordered (program sch) R) (byCut sch k)) X e t w f := by
  have cov : Covers (maskP (program sch) (byCut sch k)) X.cause := by
    apply basis_cause ((Clocked.serial sch).mask (byCut sch k))
      ((trace_ranked u.bytes cold p).mask (byCut sch k)) (R := restricted R (byCut sch k)) _ ok
    intro i j pair
    rw [← basis_cut] at pair
    exact ⟨pair.1,pair.2.1,direct i j (.inl pair.2.2)⟩
  refine ⟨cutReads u cold (R := restricted R (byCut sch k)) ok cov,?_⟩
  intro e lt t w f
  apply cutPath u cold (R := restricted R (byCut sch k)) ok cov _ e lt t w f
  intro i j d on0
  exact ok.programOrderCausal ⟨depsInside u cold p d on0,on0,direct i j (.inr d)⟩

def FamilyAt (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) :=
  Family (maskP (ordered (program sch) R) (active sch)) (maskX X (active sch))
    (date sch) (byCut sch)

theorem leastRun (g : Generates u cold p R) (sub : ∀ i j, R i j → prior sch i j) :
    let X := least sch R
    LocalRun u cold R X ∧ Paths u cold R X ∧ FamilyAt u cold R X ∧
    ∀ Y, Consistent (ordered (program sch) R) Y → ∀ i j, X.cause i j → Y.cause i j := by
  have ok := least_ok (_root_.W2.Stream.spans u.bytes cold p) sub (generated u cold g)
  obtain ⟨run,data⟩ := paths u cold g ok
  exact ⟨run,data,run.clock.mpr (least_time sub),fun _ good _ _ e => Chain.causal e good⟩

theorem universal_iff (g : Generates u cold p R) (sub : ∀ i j, R i j → prior sch i j) :
    (∀ X, Consistent (ordered (program sch) R) X →
      LocalRun u cold R X ∧ Paths u cold R X ∧ FamilyAt u cold R X) ↔ Across sch R := by
  rw [← across_iff (_root_.W2.Stream.spans u.bytes cold p) sub (generated u cold g)]
  constructor
  · intro all X ok
    obtain ⟨run,_,time⟩ := all X ok
    exact run.clock.mp time
  intro all X ok
  obtain ⟨run,path⟩ := paths u cold g ok
  exact ⟨run,path,run.clock.mpr (all X ok)⟩

theorem guardedRun (ok : Consistent (ordered (program sch) (guarded u cold p)) X) :
    LocalRun u cold (guarded u cold p) X ∧ Paths u cold (guarded u cold p) X ∧
      FamilyAt u cold (guarded u cold p) X :=
  (universal_iff u cold (guardedGenerate u cold p) (guardedSub u cold p)).mpr
    (guardedAcross u cold p) X ok

#assert_proof_axioms linksSub
#assert_proof_axioms guardedSub
#assert_proof_axioms guardedAcross
#assert_proof_axioms linksGenerate
#assert_proof_axioms guardedGenerate
#assert_proof_axioms generated
#assert_proof_axioms paths
#assert_proof_axioms generatedCut
#assert_proof_axioms leastRun
#assert_proof_axioms universal_iff
#assert_proof_axioms guardedRun
#print axioms universal_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
