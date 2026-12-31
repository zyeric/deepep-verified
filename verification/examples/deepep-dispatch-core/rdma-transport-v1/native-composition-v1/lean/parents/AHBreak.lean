import AHNecessary

/-! "First" is along this particular scheduled prefix. It does not mean
minimum among all possible inputs and interleavings. -/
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

structure Breaks (u : Run a) (d : D) (i : Nat) : Prop where
  before : World.Reach a (u.state i)
  edge : World.tick a (u.offer i) (u.state i) = some (u.state (i+1))
  after : World.Reach a (u.state (i+1))
  native : ∀ n, HistorySafe u n
  fits : Reads u d i
  misses : ¬ReadAt u d i
  sharp : ∀ c n, (∃ t fs, Coupled u c d n t fs) ↔ n ≤ i

theorem breaksAt (init : u.state 0 = World.initial a) (ok : Reads u d i)
    (bad : ¬ReadAt u d i) : Breaks u d i := by
  refine ⟨u.reached i,u.step i,u.reached _,safe u init,ok,bad,?_⟩
  intro c n
  rw [iffReads u init c d n]
  exact ⟨fun reads => Nat.le_of_not_gt (fun lt => bad (reads i lt)),
    fun le j lt => ok j (Nat.lt_of_lt_of_le lt le)⟩

theorem nextReads (ok : Reads u d i) (now : ReadAt u d i) : Reads u d (i+1) := by
  intro j lt
  by_cases eq : j = i
  · subst j; exact now
  exact ok j (by omega)

theorem nonendpoint {f : Nat → Nat} (mono : ∀ i j, i ≤ j → f i ≤ f j)
    (lt : f k < q) (gt : q < f (k+1)) : ∀ i, f i ≠ q := by
  intro j eq
  by_cases le : j ≤ k
  · have := mono _ _ le; omega
  have := mono (k+1) j (by omega); omega

namespace Gap
/-- Dense tickets 0,1. Both miss row 0 and hit row 1. -/
def launch : Launch where
  length s := if s = 0 then 2 else 0
  cut _ := 2
  mask _ d _ := if d = 0 then 2 else 0

abbrev input := launch.slice 0

def jobs : List Site :=
  [.start 0 0,.mark 0 0 0,.mark 0 0 0,.start 0 1,.mark 0 1 0,.mark 0 1 0,.submit 0 0,.deliver 0 0]

def base (i : Nat) : Site :=
  if i < 8 then jobs[i]?.getD .idle else if i < 17 then .run 0 0 else .scan 0

def choose (value : Nat) (i : Nat) : Attempt :=
  if i = 18 then ⟨.scan 0,fun l => if l = activeLane 0 then some value else none⟩
  else fresh (base i)

def sample (value : Nat) : Run input := driveRun .initial (choose value)

theorem fits (k : Nat) : Reads (sample k) 0 18 := by
  apply latest _ 0 rfl
  intro j lt
  have eq : (sample k).offer j = fresh (base j) := by
    change choose k j = _
    simp [choose,show j ≠ 18 by omega]
  unfold Run.values
  rw [eq]
  exact World.latestValues _ _ _

end Gap
#assert_proof_axioms breaksAt
#assert_proof_axioms Gap.fits
end Q1.Progress.CreditBridge.Lift
