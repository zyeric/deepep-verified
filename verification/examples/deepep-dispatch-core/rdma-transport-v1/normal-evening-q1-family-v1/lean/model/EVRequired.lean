import AMJoinFinanced
import AMFairCases

/-! Turn the completed counters and row history of the concrete
seven-token launch into occurrences on its original attempt stream. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Omit

open Independent (B)
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

def Seen (v : Pair.Trace B) (m : Nat) (site : Site) :=
  ∃ c i, i < m ∧ (v.channel c).site i = site

/-- Channel one carries all five required attempts. The start's
position zero is local to that channel's slice. -/
theorem requiredOnOne {v : Pair.Trace B} {m : Nat}
    (cold : v.state 0 = Pair.initial B) (done : v.Finished m) :
    (∃ i, i < m ∧ (v.channel 1).site i = .deliver 0 0) ∧
    (∃ i, i < m ∧ (v.channel 1).site i = .apply 0 0) ∧
    (∃ i, i < m ∧ (v.channel 1).site i = .waitCopy 0 1) ∧
    (∃ i, i < m ∧ (v.channel 1).site i = .finishRead 0 1) ∧
    (∃ i, i < m ∧ (v.channel 1).site i = .start 0 0) := by
  let u := v.channel 1
  have init : u.state 0 = World.initial (B.slice 1) := congrFun cold 1
  have complete : Complete (B.slice 1) (u.cut m) := done.complete 1
  have total : (B.slice 1).total 0 0 = 5 := Independent.shape.2.2.2.2.1
  have landedZero : Extra.Fifo.landed u 0 0 0 = 0 := by
    unfold Extra.Fifo.landed
    rw [init] <;> rfl
  have landedNow : 0 < Extra.Fifo.landed u 0 0 m := by
    have all : Extra.Fifo.landed u 0 0 m = (B.slice 1).total 0 0 :=
      (complete.links 0 0).2.2.1
    rw [all, total]
    decide
  obtain ⟨j, jBefore, jCross⟩ := Extra.Fifo.find landedZero landedNow
  have delivered := ((Extra.Fifo.effects u 0 0 j).2.1
    (Nat.lt_of_le_of_lt jCross.1 jCross.2)).1
  have appliedZero : Extra.Fifo.applied u 0 0 0 = 0 := by
    unfold Extra.Fifo.applied
    rw [init] <;> rfl
  have appliedNow : 0 < Extra.Fifo.applied u 0 0 m := by
    have capacity : (B.slice 1).total 0 0 ≤ Extra.Fifo.applied u 0 0 m + 4 :=
      (complete.links 0 0).2.2.2.2
    rw [total] at capacity
    omega
  obtain ⟨k, kBefore, kCross⟩ := Extra.Fifo.find appliedZero appliedNow
  have paid := ((Extra.Fifo.effects u 0 0 k).2.2
    (Nat.lt_of_le_of_lt kCross.1 kCross.2)).1
  have positiveReport : 0 < ((u.cut m).port 0 1).report 0 := by
    rw [complete.reports 0 1 0, total]
    decide
  have visited : 0 < (CreditBridge.atRow u 0 0 1 m).safe :=
    Nat.lt_of_lt_of_le positiveReport (CreditBridge.rowBounds (u.sound m) 0 0 1).1
  obtain ⟨_, wait, _, waitBefore, _, completion⟩ :=
    CreditBridge.finished u 0 0 1 init visited
  have routed : ((B.slice 1).cfg 0 1).routed 0 0 = true := by decide +kernel
  rw [ite_eq_left routed] at completion
  have takenZero : Q1.Progress.Output.taken u 0 1 0 = 0 := by
    unfold Q1.Progress.Output.taken
    rw [init] <;> rfl
  have takenNow : 0 < Q1.Progress.Output.taken u 0 1 m := by
    have all : Q1.Progress.Output.taken u 0 1 m = (B.slice 1).rows 0 1 :=
      (complete.windows 0 1).2.1
    rw [all]
    decide +kernel
  obtain ⟨f, fBefore, fCross⟩ := Extra.Fifo.find takenZero takenNow
  have readFinished := (Q1.Progress.Output.takenAt fCross).1
  have localToken : 0 < (B.slice 1).count 0 := by decide +kernel
  have joined : ((u.state m).tx 0).joined (B.slice 1) 0 = true := complete.joined 0
  have packed : ((u.state m).tx 0).packed 0 = true :=
    (of_decide_eq_true joined 0 (List.mem_range.mpr localToken)).1
  obtain ⟨a, aBefore, aPack⟩ := CreditBridge.packBefore u 0 init packed
  have started := (CreditBridge.packSite u 0 aPack).1
  exact ⟨⟨j, jBefore, delivered⟩, ⟨k, kBefore, paid⟩, ⟨wait, waitBefore, completion.2.2⟩,
    ⟨f, fBefore, readFinished⟩, ⟨a, aBefore, started⟩⟩

theorem required {v : Pair.Trace B} {m : Nat}
    (cold : v.state 0 = Pair.initial B) (done : v.Finished m) :
    Seen v m (.deliver 0 0) ∧ Seen v m (.apply 0 0) ∧
    Seen v m (.waitCopy 0 1) ∧ Seen v m (.finishRead 0 1) ∧ Seen v m (.start 0 0) := by
  obtain ⟨⟨j, jBefore, delivered⟩, ⟨k, kBefore, paid⟩, ⟨w, wBefore, waited⟩,
    ⟨f, fBefore, finished⟩, ⟨a, aBefore, started⟩⟩ := requiredOnOne cold done
  exact ⟨⟨1, j, jBefore, delivered⟩, ⟨1, k, kBefore, paid⟩, ⟨1, w, wBefore, waited⟩,
    ⟨1, f, fBefore, finished⟩, ⟨1, a, aBefore, started⟩⟩

#assert_proof_axioms requiredOnOne
#assert_proof_axioms required
#print axioms required
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Omit
