import BJourney

namespace Q1.Progress.Native.Joint.Observe
open Routed (recorded)
variable {c e : D} {fuel : Nat}

structure Witnesses (c : D) (out : Journal) (x : Stamp) (times : Positions) : Prop where
  every : ∀ v : Pair.Trace recorded, Realizes v (tape whole.offer out.cut) →
    Captures out (v.channel c) ∧ Journey out v c x times ∧
    ∀ x' times', Journey out v c x' times' → x = x' ∧ times = times'

/-- A single set of clocks for the issued and received credit, and
for both reader routes, before choosing either future or any third one. -/
theorem certified (diff : c ≠ e) (good : (inspect c fuel).reached = true) :
    let j := inspect c fuel
    let p := tape whole.offer j.cut
    ∃ w x y times, ArchivedFork p (whole.state j.cut) c e whole w x y ∧
      Witnesses c j x times ∧ Journey j whole c x times ∧ Journey j w c x times := by
  let j := inspect c fuel
  let p := tape whole.offer j.cut
  obtain ⟨w,x,y,branch⟩ := certifies diff good
  have pos : j.cut = p.length := exactCut branch good
  have r := branch.paths.tape
  have paid (v) (yes : Realizes v p) : Epoch recorded c (v.channel c) 0 0 4 j.cut x := by
    rw [pos]
    exact (branch.before v yes).1
  obtain ⟨ts,one⟩ := journey (preserves c fuel) (paid whole r.1)
  have all : Witnesses c j x ts := by
    constructor
    intro v member
    have log := replays r.1 v member pos
    obtain ⟨other,two⟩ := journey log (paid v member)
    have same : CommonPast (whole.channel c) (v.channel c) j.cut := by
      rw [pos]; exact r.1.coincide member c
    obtain rfl := Journey.unique same one two
    refine ⟨log,two,?_⟩
    intro x' ts' alt
    obtain rfl := same.epochEq one.source alt.source
    exact ⟨rfl,Journey.unique same one alt⟩
  exact ⟨w,x,y,ts,branch,all,one,(all.every w r.2).2.1⟩

#assert_proof_axioms certified
end Q1.Progress.Native.Joint.Observe
