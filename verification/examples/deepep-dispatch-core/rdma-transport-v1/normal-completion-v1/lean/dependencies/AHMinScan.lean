import AHMinFill

/-! Use the original Scanner.tick and Site.scan for a pass over the
actual held reports. The table below is used only to reduce the scanner
expression. Congruence follows from the exact reports and flags. -/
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
def plain : Ports := fun _ => ⟨fun s => if s = 0 then 4 else 0,0,false,0,0,0⟩

theorem RowsAtFour.equal {p : Ports} (h : RowsAtFour p) (b : Scanner) :
    b.tick p (Q1.Progress.latest p) = b.tick plain (Q1.Progress.latest plain) := by
  have reports (r : R) : (p r).report = (plain r).report := by
    funext s
    rcases two s with rfl|rfl
    · exact (h r).2.1
    exact (h r).2.2
  have flags (r : R) : (p r).retired = (plain r).retired := (h r).1
  simp only [Scanner.tick,Scanner.observe,Scanner.visit,Q1.Progress.latest,reports,flags]

def cycleAt : Nat → Scanner
  | 0 => {}
  | k+1 => (cycleAt k).tick plain (Q1.Progress.latest plain)

theorem stage : (cycleAt 15).cursor = 7 ∧ (cycleAt 15).exited = false ∧
    (cycleAt 15).flags = some (fun _ => false) ∧
    (cycleAt 15).sample (activeLane 0) = some 4 ∧ (cycleAt 15).issued 0 = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def lowerHead : Attempt := ⟨.scan 0,fun l => if l = activeLane 0 then some 3 else none⟩

structure PassAt (u : Run input) (n : Nat) : Prop extends Start u n where
  earlier : ∀ i, i < 15 → u.offer (n+i) = fresh (.scan 0)
  changed : u.offer (n+15) = lowerHead
  closing : u.offer (n+16) = fresh (.scan 0)

def plan (n i : Nat) : Attempt :=
  if i < n then portion.offer i else if i = n+15 then lowerHead else fresh (.scan 0)

def driven (n : Nat) : Run input := driveRun .initial (plan n)

theorem feasible : ∃ n, PassAt (driven n) n := by
  obtain ⟨n,atN⟩ := start
  have same : Same portion (driven n) n := by
    refine ⟨rfl,?_⟩
    intro i lt
    change portion.offer _ = plan n i
    rw [plan,ite_eq_left lt]
  refine ⟨n,atN.transfer same,?_,?_,?_⟩
  · intro i lt
    change plan n _ = _
    rw [plan,ite_eq_right (by omega),ite_eq_right (by omega)]
  · change plan n _ = _
    rw [plan,ite_eq_right (by omega),ite_eq_left rfl]
  change plan n _ = _
  rw [plan,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem PassAt.transfer (x : PassAt baseRun n) (same : Same baseRun v' (n+17)) :
    PassAt v' n :=
  ⟨x.toStart.transfer (same.restrict (by omega)),
    fun i lt => (same.2 _ (by omega : n+i < n+17)).symm.trans (x.earlier i lt),
    (same.2 _ (by omega : n+15 < n+17)).symm.trans x.changed,
    (same.2 _ (by omega : n+16 < n+17)).symm.trans x.closing⟩

theorem PassAt.ports (x : PassAt baseRun n) (i : Nat) (lt : i ≤ 16) :
    (baseRun.state (n+i)).ports 0 = (baseRun.state n).ports 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have site : baseRun.site (n+i) = .scan 0 := by
      by_cases hi : i < 15
      · rw [Run.site,x.earlier i hi]; rfl
      obtain rfl : i = 15 := by omega
      rw [Run.site,x.changed]; rfl
    rw [←Nat.add_assoc,baseRun.next,site]
    exact ih (by omega)

theorem PassAt.state (x : PassAt baseRun n) (i : Nat) (lt : i ≤ 15) :
    board baseRun 0 (n+i) = cycleAt i := by
  induction i with
  | zero => exact x.cold
  | succ i ih =>
    have site : baseRun.site (n+i) = .scan 0 := by rw [Run.site,x.earlier i lt]; rfl
    have now : baseRun.values (n+i) = current (baseRun.cut (n+i)) := by
      rw [Run.values,x.earlier i lt]; exact World.latestValues _ _ _
    rw [board,←Nat.add_assoc,Extra.scanStep 0 (n+i) site,now,scanCurrent,cycleAt]
    change (board baseRun 0 (n+i)).tick ((baseRun.state (n+i)).ports 0)
      (Q1.Progress.latest ((baseRun.state (n+i)).ports 0)) = _
    rw [ih (by omega),x.ports i (by omega)]
    exact x.reports.equal _

theorem PassAt.prior (x : PassAt baseRun n) : Reads baseRun 0 (n+15) := by
  apply latest _ _ x.init
  intro i lt
  by_cases before : i < n
  · exact x.currentBefore i before
  have eq : i = n+(i-n) := by omega
  rw [eq,Run.values,x.earlier _ (by omega)]
  exact World.latestValues _ _ _

#assert_proof_axioms feasible
#assert_proof_axioms PassAt.state
#assert_proof_axioms PassAt.prior
end Three
end Q1.Progress.CreditBridge.Lift
