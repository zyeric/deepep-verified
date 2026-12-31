import AHUnderpayEnd
import AHOnlyHistory
import AHFreshCut
import AHHole
import AHOutput
import AHToken

/-! Public safety interface. One actual trace supplies every native
receipt. All F2 matches refer to that same receipt. No use of the
partner's new work is required to import this module. -/
namespace Q1.Progress.CreditBridge
open Lift (Coupled Completed Generations AllOld Reuses)
open Lift.NativeVote (Audit Receipt CompleteReceipt Recognized)
variable {l : Launch} {c d : D} {s : S} {n i j : Nat} {x : World} {p : List Attempt}

theorem auditSlice (h : Lift.Slice l c p x) (u : Run (l.slice c))
    (cold : u.state 0 = World.initial (l.slice c)) (eq : Lift.Tape u n = p) :
    u.state n = x ∧ Audit u c n :=
  ⟨(h.actual u n cold eq).1,Lift.NativeVote.audit _ cold c n⟩

theorem completedReceipt (v : Pair.Trace l) (cold : v.state 0 = Pair.initial l)
    (endAt : v.Finished n) (limit : j < (l.slice c).total d s) (wrap : 4 ≤ j) :
    let u := v.channel c
    ∃ i h, CompleteReceipt u c d s n i j h ∧
      (∀ k z, Receipt u d s k j z → k = i ∧ z = h) ∧
      ∀ t fs, Coupled u c d n t fs → Completed u c d n t fs ∧
        Recognized u c d s i j h fs ∧ AllOld u c d s n i j fs ∧
        ∀ q, Reuses q j → ∀ r, Generations u c d s r n i j q fs := by
  intro u
  obtain ⟨i,h,pay⟩ := Lift.NativeVote.finish (congrFun cold c) (endAt.complete c) limit wrap c
  refine ⟨i,h,pay,fun _ _ other => other.only pay.paid,?_⟩
  intro t fs exactAt
  have matched := pay.identified n pay.before t fs exactAt
  exact ⟨exactAt.completed (endAt.complete c),matched.1,matched.2,pay.generations t fs exactAt⟩

def Received (l : Launch) (c d : D) (s : S) (n j : Nat) :=
  let u := (Pair.client l).channel c
  let p := (Lift.real l c d).point n
  ∃ i h, CompleteReceipt u c d s n i j h ∧ Recognized u c d s i j h p.frames ∧
    AllOld u c d s n i j p.frames ∧
    ∀ q, Reuses q j → ∀ r, Generations u c d s r n i j q p.frames

theorem receive (endAt : (Pair.client l).Finished n)
    (hi : j < (l.slice c).total d s) (lo : 4 ≤ j) : Received l c d s n j := by
  obtain ⟨i,h,pay,_,matched⟩ := completedReceipt _ rfl endAt hi lo
  let p := (Lift.real l c d).point n
  exact ⟨i,h,pay,(matched p.atCut p.frames p.paired).2⟩

theorem fifthReceipt :
    ∃ n, (Pair.client Trial.five).Finished n ∧ Received Trial.five 0 0 0 n 4 := by
  obtain ⟨n,fin⟩ := (Pair.runLaunch Trial.five).2
  exact ⟨n,fin,receive fin (by change 4 < Trial.input.total 0 0; rw [Trial.geometry.1]; decide)
    (Nat.le_refl _)⟩

open Routed (recorded bySource)

theorem routedReceipt :
    recorded.source = recorded ∧ (Pair.client recorded).Fair ∧
    ∃ n, (Pair.client recorded).Finished n ∧
      (∀ c i, Audit ((Pair.client recorded).channel c) c i) ∧
      (∀ c d, Lift.RecordedInput.CoveredAt c d n ∧
        ∀ s j, j < bySource c d s → 4 ≤ j → Received recorded c d s n j) ∧
      Received recorded 0 0 0 n 60 ∧
      ∀ m : Fin 15, Reuses (4*m.val) 60 := by
  obtain ⟨fair,n,fin⟩ := Pair.runLaunch recorded
  refine ⟨Routed.sourceSplit,fair,n,fin,fun c => Lift.NativeVote.audit _ rfl c,?_,?_,?_⟩
  · intro c d
    refine ⟨Lift.RecordedInput.cover c d (fin.complete c),?_⟩
    intro s j hi lo
    exact receive fin (Nat.lt_of_lt_of_eq hi (Routed.demands c d s).1.symm) lo
  · exact receive fin (by rw [(Routed.demands 0 0 0).1]; decide +kernel) (by decide)
  intro m; unfold Reuses; omega

#assert_proof_axioms auditSlice
#assert_proof_axioms completedReceipt
#assert_proof_axioms fifthReceipt
#assert_proof_axioms routedReceipt
#print axioms completedReceipt
#print axioms routedReceipt
end Q1.Progress.CreditBridge
