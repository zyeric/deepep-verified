import AHMinScan

/-! A real charge of three. It was the last reader's fabricated
value of three, not its report of four, that lowered the minimum.
All clocks below refer to the one original trace. -/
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
theorem PassAt.site (x : PassAt baseRun n) : baseRun.site (n+15) = .scan 0 := by
  rw [Run.site,x.changed]; rfl

theorem PassAt.asked (x : PassAt baseRun n) :
    (baseRun.state (n+15)).asks input (activeLane 0) (baseRun.site (n+15)) =
      some (.report 0 7 0) := by
  have st : (baseRun.state (n+15)).scan 0 = cycleAt 15 := x.state _ (Nat.le_refl _)
  rw [x.site]
  simp only [World.asks,st,stage.1,stage.2.1,stage.2.2.1,lane_source_active]
  rfl

theorem PassAt.height (x : PassAt baseRun n) :
    report baseRun 0 0 7 (n+15) = 4 := by
  change ((baseRun.state (n+15)).ports 0 7).report 0 = 4
  rw [x.ports _ (by decide)]
  exact (x.reports _).2.1

theorem PassAt.result (x : PassAt baseRun n) :
    baseRun.values (n+15) (.report 0 7 0) (activeLane 0) = 3 := by
  have site : (baseRun.offer (n+15)).site = .scan 0 := x.site
  have ask : (baseRun.state (n+15)).asks input (activeLane 0) (.scan 0) =
      some (.report 0 7 0) := x.site ▸ x.asked
  have offer : (baseRun.offer (n+15)).sample (activeLane 0) = some 3 := by
    rw [x.changed]; simp [lowerHead]
  have value : Word.value ((baseRun.state (n+15)).cut input) (.report 0 7 0) = 4 := x.height
  simp only [Run.values,World.values,site,ask,ite_true,offer,value,Option.getD_some]
  rfl

theorem PassAt.effective (x : PassAt baseRun n) :
    raw baseRun 0 0 7 (n+15) = 3 := by rw [raw,x.result,x.height]; decide

theorem PassAt.next (x : PassAt baseRun n) :
    let b := board baseRun 0 (n+16)
    b.cursor = 8 ∧ b.exited = false ∧ b.issued 0 = 0 ∧ b.sample (activeLane 0) = some 3 := by
  have step : board baseRun 0 (n+16) =
      (cycleAt 15).visit ((baseRun.state (n+15)).ports 0)
        (scanRead (baseRun.values (n+15)) 0) 7 (fun _ => false) := by
    rw [show n+16 = n+15+1 by omega,board,Extra.scanStep 0 (n+15) x.site]
    have st : (baseRun.state (n+15)).scan 0 = cycleAt 15 := x.state _ (Nat.le_refl _)
    rw [st]
    rfl
  have hi : ((baseRun.state (n+15)).ports 0 7).report 0 = 4 := x.height
  intro b
  dsimp only [b]
  rw [step]
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [Scanner.visit,scanRead,lane_source_active,stage.2.2.2.1,x.result,hi]
  rfl

theorem PassAt.rise (x : PassAt baseRun n) :
    At (issued baseRun 0 0) (n+16) 3 := by
  obtain ⟨cursor,active,old,minimum⟩ := x.next
  have nonempty : (board baseRun 0 (n+16)).empty = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have none := (Scanner.empty_iff _).mp yes (activeLane 0)
    rw [minimum] at none; contradiction
  have atClose : baseRun.site (n+16) = .scan 0 := by rw [Run.site,x.closing]; rfl
  have made : issued baseRun 0 0 (n+16+1) = 3 := by
    rw [issued,Extra.scanStep 0 (n+16) atClose]
    unfold board at *
    simp [Scanner.tick,active,cursor,Scanner.finish,nonempty,Scanner.paid,minimum,old]
    rfl
  change issued baseRun 0 0 (n+16) = 0 at old
  exact ⟨by rw [old,made]; decide,made⟩

theorem PassAt.broken (x : PassAt baseRun n) : Breaks baseRun 0 (n+15) := by
  refine breaksAt x.init x.prior ?_
  intro fit
  obtain ⟨i,_,eq⟩ := fit.scan _ _ x.asked
  exact x.absent i (eq.trans x.effective)

theorem PassAt.voter (x : PassAt baseRun n) :
    Row baseRun 0 0 7 (n+16) 3 (n+15) 28 4 := by
  have vote : RangeVote baseRun 0 0 7 (n+15) 3 := by
    refine ⟨x.site,?_,by rw [x.height]; decide,.inr ⟨x.asked,Nat.le_of_eq x.effective.symm⟩⟩
    rw [x.state _ (Nat.le_refl _)]
    exact stage.1
  have same : Since baseRun 0 (n+15) (n+16) := by
    intro j lo hi _
    have eq : j = n+15 := by omega
    rw [eq,x.state _ (Nat.le_refl _),stage.1]; decide
  obtain ⟨i,k,row⟩ := NativeVote.rowFor x.init vote (by omega : n+15 < n+16) same (by decide)
  have cover := row.covers
  have chosen : NativeVote.value baseRun 0 0 7 (n+15) = 3 := by
    rw [NativeVote.value,ite_eq_right (by rw [x.asked]; simp)]; exact x.effective
  rw [chosen] at cover
  have ref : NativeVote.Covers (report baseRun 0 0 7) 3 (n+15) 28 4 :=
    ⟨by have := x.edge; omega,by rw [x.low]; decide,by decide,x.high,cover.increasing⟩
  obtain ⟨rfl,rfl⟩ := ref.only cover
  exact row

#assert_proof_axioms PassAt.broken
#assert_proof_axioms PassAt.rise
#assert_proof_axioms PassAt.voter
end Three
end Q1.Progress.CreditBridge.Lift
