import AHNoSnapshot

/-! A second contender fails while the high bit holds the lock. A
later submit at a real hole cannot send. One common global prefix
retains the attempted collision, the out-of-order mark, the two
advance microsteps and the separate publication. -/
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


namespace Hole
open Cases (left racing blocked hole filled)
def sites : List Site :=
  [.start 0 2,.start 0 0,.mark 0 2 0,.mark 0 0 0,.mark 0 2 0,.submit 0 0,
   .mark 0 0 0,.mark 0 0 0,.submit 0 0,.deliver 0 0]
def run : Run left := driveRun .initial fun i => fresh (sites[i]?.getD .idle)

theorem shared :
    run.state 3 = racing ∧ run.state 4 = blocked ∧ run.state 6 = hole ∧ run.state 9 = filled := by
  have go (i) : run.state (i+1) = (run.state i).advance left (sites[i]?.getD .idle)
      (current (run.cut i)) := by
    rw [run.next]
    change World.advance _ _ _ ((run.state i).values left ⟨sites[i]?.getD .idle,fun _ => none⟩) = _
    rw [World.latestValues]; rfl
  have at3 : run.state 3 = racing := by rw [go 2]; unfold Run.cut; rw [go 1]; unfold Run.cut; rw [go 0]; rfl
  have at4 : run.state 4 = blocked := by rw [go 3]; unfold Run.cut; rw [at3]; rfl
  have at6 : run.state 6 = hole := by rw [go 5]; unfold Run.cut; rw [go 4]; unfold Run.cut; rw [at4]; rfl
  have at9 : run.state 9 = filled := by
    rw [go 8]; unfold Run.cut; rw [go 7]; unfold Run.cut; rw [go 6]; unfold Run.cut; rw [at6]; rfl
  exact ⟨at3,at4,at6,at9⟩

def first : List Tag := [.land (Input.warp 2) 1]
def sent : List Tag := first ++ [.land (Input.warp 0) 0,.advance,.advance]
def posted : List Tag := sent ++ [.post 2]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem facts :
    Hold run 0 0 3 1 ∧ Hold run 0 0 4 1 ∧
    covered (run.state 6) 0 0 1 ∧ ¬covered (run.state 6) 0 0 0 ∧
    (run.state 6).ready 0 0 = 0 ∧ ((run.state 6).wire 0 0).sent = 0 ∧
    (run.state 9).ready 0 0 = 2 ∧ ((run.state 9).wire 0 0).sent = 2 ∧
    (run.state 9).tails 0 0 = 0 ∧ (run.state 10).tails 0 0 = 2 ∧
    expected run 0 0 3 = [] ∧ expected run 0 0 5 = [] ∧
    (List.range 6).flatMap (expected run 0 0) = first ∧
    (List.range 9).flatMap (expected run 0 0) = sent ∧
    (List.range 10).flatMap (expected run 0 0) = posted := by
  unfold Hold
  decide +kernel

theorem collision :
    HistorySafe run 10 ∧
    ∃ p f v g t h, Coupled run 0 0 6 p f ∧ Coupled run 0 0 9 v (f ++ g) ∧
      Coupled run 0 0 10 t (f ++ g ++ h) ∧
      labels 0 f = first ∧ labels 0 (f ++ g) = sent ∧ labels 0 (f ++ g ++ h) = posted ∧
      (p.input 0).installed 1 = true ∧ (p.input 0).installed 0 = false ∧
      ForwardCredit.longest (spec left 0 0 0) (p.input 0) = 0 ∧ (p.input 0).ready = 0 ∧
      ForwardCredit.longest (spec left 0 0 0) (v.input 0) = 2 ∧ (v.input 0).ready = 2 ∧
      (v.input 0).published = 0 ∧ (t.input 0).published = 2 := by
  have ok : Reads run 0 10 := latest run 0 rfl (fun _ _ => World.latestValues _ _ _)
  obtain ⟨t,fs,endAt⟩ := exactPrefix run rfl 0 0 _ ok
  obtain ⟨v,xs,h,mid,_,rfl⟩ := endAt.cut (i := 9) (by decide)
  obtain ⟨p,f,g,start,_,rfl⟩ := mid.cut (i := 6) (by decide)
  obtain ⟨_,_,hi,lo,zero,off,full,two,none,now,_,_,f1,f2,f3⟩ := facts
  have leftAt := start.snapshot.sources 0
  have rightAt := mid.snapshot.sources 0
  exact ⟨safe _ rfl _,p,f,v,g,t,h,start,mid,endAt,(start.actions 0).trans f1,(mid.actions 0).trans f2,
    (endAt.actions 0).trans f3,(leftAt.bits 1).mpr hi,
    Bool.eq_false_iff.mpr (fun bad => lo ((leftAt.bits 0).mp bad)),
    (leftAt.ready (run.sound 6) 0).trans zero,leftAt.sent.trans off,
    (rightAt.ready (run.sound 9) 0).trans full,rightAt.sent.trans two,rightAt.published.trans none,
    (endAt.snapshot.sources 0).published.trans now⟩
end Hole

#assert_proof_axioms Hole.shared
#assert_proof_axioms Hole.facts
#assert_proof_axioms Hole.collision
end Q1.Progress.CreditBridge.Lift
