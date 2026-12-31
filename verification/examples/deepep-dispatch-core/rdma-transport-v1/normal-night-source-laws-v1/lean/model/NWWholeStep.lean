import NWAllCuts
import NWStepEdges

/-! Global threshold tests on the original graph. Later writes stay
visible in this test, so an RF bound need not be asserted separately. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead)
open Pulse (Node Reads Writes clock key)

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}
    {n i j : Nat} {c : D} {w : Word} {l : L}

def AllSteps (v : Pair.Trace B) (X : Execution Node Nat) : Prop :=
  ∀ c w i l, AtRead (v.channel c) i w l → ∀ j, StepEdges v X c w i l j

private theorem edgeAtCut (read : Reads v n (.get c w i l)) (le : j < n)
    (rise : w.value ((v.channel c).cut j) < w.value ((v.channel c).cut (j+1))) :
    (part v X n).cause (.put c w (j+1)) (.get c w i l) ↔
      X.cause (.put c w (j+1)) (.get c w i l) :=
  ⟨fun e => e.2.2,fun e =>
    ⟨⟨le,.inl (Pulse.signal_iff.mpr ⟨le,rise⟩)⟩,⟨read.1,.inr read⟩,e⟩⟩

theorem checksIffAllSteps :
    (∀ n, EdgeChecks v n (part v X n)) ↔ AllSteps v X := by
  constructor
  · intro checks c w i l ask j
    let n := max (i+1) (j+1)
    have read : Reads v n (.get c w i l) := ⟨Nat.le_max_left _ _,ask⟩
    have lt : j < n := Nat.le_max_right _ _
    have sign := checks n c w i l read j lt
    exact ⟨fun lo hi => (sign.1 lo hi).2.2,
      fun lo hi edge => sign.2 lo hi
        ((edgeAtCut (X := X) read lt (Nat.lt_of_le_of_lt lo hi)).mpr edge)⟩
  · intro checks n c w i l read j lt
    have sign := checks c w i l read.2 j
    exact ⟨fun lo hi =>
      (edgeAtCut (X := X) read lt (Nat.lt_of_lt_of_le lo hi)).mpr (sign.1 lo hi),
      fun lo hi edge => sign.2 lo hi edge.2.2⟩

private theorem departure (f : Nat → Nat) (q t : Nat) (zero : f 0 = 0)
    (up : q < f t) : ∃ j, j < t ∧ f j ≤ q ∧ q < f (j+1) := by
  induction t with
  | zero => rw [zero] at up; exact (Nat.not_lt_zero _ up).elim
  | succ t ih =>
    rcases Nat.lt_or_ge q (f t) with low | high
    · obtain ⟨j,lt,lo,hi⟩ := ih low
      exact ⟨j,Nat.lt_succ_of_lt lt,lo,hi⟩
    · exact ⟨t,Nat.lt_succ_self _,high,up⟩

/-- An actual RF from beyond the read forces an edge from the first
write leaving its native sample. Only the negative half is used here. -/
theorem retainedOfExit (cold : v.state 0 = Pair.initial B)
    (ok : Consistent (allIssues v) (visible v X))
    (ask : AtRead (v.channel c) i w l)
    (exit : ∀ j, w.value ((v.channel c).cut j) ≤ (v.channel c).values i w l →
      (v.channel c).values i w l < w.value ((v.channel c).cut (j+1)) →
        ¬ X.cause (.put c w (j+1)) (.get c w i l)) :
    clock (X.readsFrom (.get c w i l)) ≤ i := by
  let r : Node := .get c w i l
  have rd : (allIssues v).access r = .read :=
    allRead.mpr ⟨Nat.lt_succ_self _,ask⟩
  have actual : Written v (X.readsFrom r) := allWrite.mp (ok.rfIsWrite rd)
  have addr : key (X.readsFrom r) = (c,w) := ok.rfSameAddress rd
  have sync : (visible v X).cause (X.readsFrom r) r :=
    ok.directSyncCausal rd actual (allRead.mp rd) addr
  change clock (X.readsFrom r) ≤ i
  cases rf : X.readsFrom r with
  | get => rw [rf] at actual; exact False.elim actual
  | put d z t =>
    rw [rf] at actual addr sync
    obtain ⟨hd,hz⟩ := Prod.mk.inj addr
    subst d z
    change t ≤ i
    apply Nat.le_of_not_gt
    intro future
    have init : (v.channel c).state 0 = World.initial (B.slice c) := congrFun cold c
    have zero : w.value ((v.channel c).cut 0) = 0 := by
      rw [Run.cut,init,Q1.Progress.Evening.Interval.zero]
    have lt : (v.channel c).values i w l < w.value ((v.channel c).cut t) :=
      Nat.lt_of_le_of_lt (Q1.Progress.Evening.Interval.upper _ _ _ _) (actual.2 i future)
    obtain ⟨j,earlier,lo,hi⟩ :=
      departure (fun k => w.value ((v.channel c).cut k)) _ t zero lt
    apply exit j lo hi
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt earlier) with less | eq
    · have atJ : Written v (.put c w (j+1)) :=
        Pulse.signal_iff.mpr ⟨Nat.lt_succ_self _,Nat.lt_of_le_of_lt lo hi⟩
      have edge := ok.programOrderCausal (a := .put c w (j+1)) (b := .put c w t)
        ⟨atJ,actual,rfl,Nat.succ_pos _,less⟩
      exact (ok.causeTrans edge sync).2.2
    · change j+1 = t at eq
      rw [eq]
      exact sync.2.2

theorem streamIffWhole (cold : v.state 0 = Pair.initial B) :
    Stream v X ↔ Consistent (allIssues v) (visible v X) ∧ AllSteps v X := by
  constructor
  · intro s
    exact ⟨(allCutsIffRetained.mp s.cuts).1,
      checksIffAllSteps.mp (fun n => (s.tape n).edgeChecks)⟩
  · rintro ⟨ok,steps⟩
    have cuts : ∀ n, Consistent (issuer v n) (part v X n) := by
      refine allCutsIffRetained.mpr ⟨ok,?_⟩
      intro r seen
      cases r with
      | put => exact False.elim seen
      | get c w i l =>
        exact Nat.le_succ_of_le (retainedOfExit cold ok seen.2
          (fun j => (steps c w i l seen.2 j).2))
    apply stream_iff_cofinalTape.mpr
    intro n
    exact ⟨n,Nat.le_refl _,((checksIffAllSteps.mpr steps) n).tape cold (cuts n)⟩

#assert_proof_axioms checksIffAllSteps
#assert_proof_axioms retainedOfExit
#assert_proof_axioms streamIffWhole
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Whole
