import BCuts

/-! An executable client for the strict-change predicate. It reuses the
native evaluator through Stream.run. Two independent observations refer
to exactly the alternating Pair execution and its original global slots. -/
namespace Q1.Progress.Native.Joint.Meter
open Potential (score)
open Execute (localRuns actual)
variable {B : Launch} {c : D}

def watch (a : Input) (x : World) (_ : Attempt) (y : World) : Option Unit :=
  if score (x.cut a) < score (y.cut a) then some () else none

def done (a : Input) (x : World) := (Evaluate.Probe.mk 0 x).done a

def order (sites : List Site) (i : Nat) := fresh (cycle sites .idle i)

def run (B : Launch) (c : D) (fuel : Nat) :=
  let a := B.slice c
  Stream.run a (done a) (watch a) (order (roster a)) (World.initial a) fuel

theorem step (B : Launch) (c : D) (i : Nat) :
    Stream.event (localRuns B c) (watch (B.slice c)) i = some () ↔
      Advance (actual B) c (turn c i) := by
  let u := localRuns B c
  let w := actual B
  have eq : Alternates c (w.channel c) u := alternating (Execute.started B) c
  have before : (w.channel c).cut (turn c i) = u.cut i := eq.cuts i
  have after : (w.channel c).cut (turn c i+1) = u.cut (i+1) := by
    rw [Run.cut,eq.clock,(localTurn c i).2]; rfl
  have select : (w.offer (turn c i)).channel = c :=
    congrArg Choice.channel (turns (localRuns B) c i)
  have moving := Potential.grows (u.mono i)
  change (if score (u.cut i) < score (u.cut (i+1)) then some () else none) =
    some () ↔ Advance w c (turn c i)
  constructor
  · intro yes
    have lt : score (u.cut i) < score (u.cut (i+1)) := by
      split at yes
      · assumption
      · contradiction
    apply advance rfl
    refine ⟨select,(w.channel c).mono _,?_,fun e off =>
      Pair.isolated (w.step _) e (fun same => off (same.symm.trans select))⟩
    rw [after,before]
    exact fun same => (Nat.ne_of_lt lt) (congrArg score same.symm)
  · intro up
    have ne := up.effective.strict
    rw [after,before] at ne
    exact ite_eq_left (Nat.lt_of_le_of_ne moving.le fun same => ne (moving.equal same).symm)

def localSteps (B : Launch) (c : D) (fuel : Nat) := (run B c fuel).log.map Prod.fst

theorem observed (B : Launch) (c : D) (fuel i) :
    i ∈ localSteps B c fuel ↔
      i < (run B c fuel).last.attempts ∧ Advance (actual B) c (turn c i) := by
  have valid := (Stream.correct (localRuns B c) (done (B.slice c)) (watch (B.slice c)) fuel).1
  have eq : (i,()) ∈ (run B c fuel).log ↔
      i < (run B c fuel).last.attempts ∧ Advance (actual B) c (turn c i) :=
    (valid.records i ()).trans (and_congr_right fun _ => step B c i)
  rw [← eq,localSteps]
  constructor
  · intro mem
    obtain ⟨⟨j,⟨⟩⟩,inside,rfl⟩ := List.mem_map.mp mem
    exact inside
  · exact fun h => List.mem_map.mpr ⟨_,h,rfl⟩

theorem once (B : Launch) (c : D) (fuel) : (localSteps B c fuel).Nodup :=
  (Stream.sorted (localRuns B c) (done (B.slice c)) (watch (B.slice c)) fuel).once

#assert_proof_axioms step
#assert_proof_axioms observed
#assert_proof_axioms once
end Q1.Progress.Native.Joint.Meter
