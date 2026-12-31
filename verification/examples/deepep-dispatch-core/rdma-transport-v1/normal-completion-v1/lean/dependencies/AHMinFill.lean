import AHMinSeed

/-! Run the frozen B roster with scan 0 temporarily withheld. The
other sites suffice to reach all eight reports at four, with the scanner
still untouched. This is only a finite prefix of the eventual fair run. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

namespace Three
open Trial (five input)
open NativeVote (Receipt CompleteReceipt Row)
variable {baseRun v' : Run input} {origin poll charge : Nat}
def RowsAtFour (p : Ports) :=
  ∀ r, (p r).retired = false ∧ (p r).report 0 = 4 ∧ (p r).report 1 = 0

theorem tailLe (u : Run input) (h : i ≤ j) :
    (u.state i).tails 0 0 ≤ (u.state j).tails 0 0 := ((u.grows h).link 0 0).published

theorem tailsAt (i : Nat) : (deferred.state i).tails 0 0 = 4 := by
  have low : (seed.state 16).tails 0 0 ≤ (seed.state 29).tails 0 0 :=
    tailLe seed (by decide : 16 ≤ 29)
  have hi : (seed.state 29).tails 0 0 ≤ (deferred.state i).tails 0 0 :=
    by rw [show seed.state 29 = deferred.state 0 from rfl]; exact tailLe deferred (Nat.zero_le i)
  have zero : issued deferred 0 0 i = 0 := by change (board deferred 0 i).issued 0 = 0; rw [frozen]
  have ok := (deferred.sound i).project.links 0 0
  have head : (deferred.state i).heads 0 0 ≤ issued deferred 0 0 i := ok.landed
  have bound : (deferred.state i).tails 0 0 ≤ (deferred.state i).heads 0 0 + 4 :=
    Nat.le_trans ok.visible (Nat.le_trans ok.submitted ok.reserved)
  have start := starts.1
  omega

theorem filled : ∃ i, RowsAtFour ((deferred.state i).ports 0) := by
  obtain ⟨i,_,except⟩ := missing.except
  refine ⟨i,?_⟩
  intro r
  have x := deferred.sound i
  have empty : (deferred.state i).tails 0 1 = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans (x.tailBound 0 1) (Nat.le_of_eq Trial.geometry.2.2.1))
  have zero : ((deferred.state i).ports 0 r).report 1 = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans ((x.endp 0 r).bound 1) (Nat.le_of_eq empty))
  have skip : (Work.consume 0 r).uses (.scan 0) = false := by simp [Work.uses]
  have go : (Work.forward 0 r).uses (.scan 0) = false := by simp [Work.uses]
  have room := ((x.project.owners 0 r).drain (except _ skip)).2.1
  have full : ((deferred.state i).ports 0 r).report 0 = (deferred.state i).tails 0 0 :=
    Nat.le_antisymm ((x.endp 0 r).bound 0)
      (Nat.le_of_not_gt fun gap => except _ go ⟨room,0,gap⟩)
  have four := full.trans (tailsAt i)
  refine ⟨?_,four,zero⟩
  apply Bool.eq_false_iff.mpr
  intro retired
  have endAt := ((x.project.owners 0 r).ended retired).2.2 0
  exact (by decide : 4 ≠ (5 : Nat)) (four.symm.trans (endAt.trans Trial.geometry.1))

structure Start (u : Run input) (n : Nat) : Prop where
  init : u.state 0 = World.initial input
  currentBefore : ∀ i, i < n → u.values i = current (u.cut i)
  edge : 29 ≤ n
  low : report u 0 0 7 28 = 0
  high : report u 0 0 7 29 = 4
  cold : board u 0 n = {}
  reports : RowsAtFour ((u.state n).ports 0)

theorem start : ∃ n, Start portion n := by
  obtain ⟨i,reports⟩ := filled
  refine ⟨29+i,rfl,fun _ _ => World.latestValues _ _ _,by omega,?_,?_,?_,?_⟩
  · rw [report,Run.cut,←sameSeed.state (by decide : 28 ≤ 29)]
    exact starts.2.1
  · rw [report,Run.cut,←sameSeed.state (Nat.le_refl _)]
    exact starts.2.2.1
  · rw [board,alsoDeferred]; exact frozen _
  rw [alsoDeferred]; exact reports

theorem Start.transfer (x : Start baseRun n) (same : Same baseRun v' n) : Start v' n := by
  have next := same.state (Nat.le_refl _)
  refine ⟨same.1.symm.trans x.init,?_,x.edge,?_,?_,?_,?_⟩
  · intro i lt
    rw [←same.values lt,Run.cut,←same.state (Nat.le_of_lt lt)]
    exact x.currentBefore _ lt
  · rw [report,Run.cut,←same.state (Nat.le_trans (by decide : 28 ≤ 29) x.edge)]; exact x.low
  · rw [report,Run.cut,←same.state x.edge]; exact x.high
  · rw [board,←next]; exact x.cold
  rw [←next]; exact x.reports

theorem Start.absent (x : Start baseRun n) : ∀ i, report baseRun 0 0 7 i ≠ 3 :=
  nonendpoint (k := 28) (fun _ _ le => ((baseRun.grows le).port 0 7).report 0)
    (by rw [x.low]; decide) (by change 3 < report baseRun 0 0 7 29; rw [x.high]; decide)

#assert_proof_axioms start
#assert_proof_axioms Start.absent
end Three
end Q1.Progress.CreditBridge.Lift
