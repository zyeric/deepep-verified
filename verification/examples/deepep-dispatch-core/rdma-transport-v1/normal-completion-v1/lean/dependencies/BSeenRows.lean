import BSeenPayment

namespace Q1.Progress.Native.Joint.Observe
open Extra.Fifo (Cross)
variable {a : Input} {u : Run a} {j : Journal} {r : R}
variable {q i m k g p l b f h n : Nat}

structure Counted (j : Journal) (u : Run a) (p l b f h g : Nat) : Prop where
  submit : Kept j u p
  publish : Kept j u l
  inspect : Kept j u b
  close : Kept j u f
  report : Kept j u h
  vote : Kept j u g
  contribution : (line u g).past.voteCount + 1 = (line u g).after.voteCount

theorem Captures.row (e : Captures j u) (x : Ballot u 0 0 r q m k p l b f h g)
    (bound : k ≤ j.cut) (side : r = 0 ∨ r = 7) : Counted j u p l b f h g := by
  have times := x.path.clocks
  have trade := x.decision
  have raised {value : Nat → Nat} {step} (c : Cross value step q) :
      value step < value (step+1) := Nat.lt_of_le_of_lt c.1 c.2
  have checked := raised (atInspect x.path.inspect).cross
  have closed := raised (atClose x.path.route).cross
  have stored := raised x.path.done
  obtain ⟨start,stop⟩ := ranked x.vote
  refine ⟨e.grew (by omega) Counters.submit x.path.endpoint.1,
    e.grew (by omega) Counters.publish (raised x.path.covers),?_,?_,?_,
    e.grew (by omega) Counters.voteCount ?_,?_⟩
  · rcases side with rfl | rfl
    · exact e.grew (by omega) (fun l => l.zero.inspected) checked
    · exact e.grew (by omega) (fun l => l.seven.inspected) checked
  · rcases side with rfl | rfl
    · exact e.grew (by omega) (fun l => l.zero.safe) closed
    · exact e.grew (by omega) (fun l => l.seven.safe) closed
  · rcases side with rfl | rfl
    · exact e.grew (by omega) (fun l => l.zero.reported) stored
    · exact e.grew (by omega) (fun l => l.seven.reported) stored
  · change rowCount (CreditBridge.board u 0 g) 0 < rowCount (CreditBridge.board u 0 (g+1)) 0
    omega
  · exact (congrArg Nat.succ start).trans stop.symm

theorem Captures.copied (e : Captures j u) (x : Copies u 0 7 0 i q) (lt : i < j.cut) :
    Kept j u i ∧ (line u i).after.seven.tail = (line u i).past.seven.tail + 1 ∧
      u.event 0 7 i = some (.copyToNvl 0 q ((line u i).past.seven.tail%4)) := by
  have cross := (atCopy x).cross
  exact ⟨e.grew lt (fun l => l.seven.copied) (Nat.lt_of_le_of_lt cross.1 cross.2),
    x.slot.2.1,x.slot.1⟩

#assert_proof_axioms Captures.row
#assert_proof_axioms Captures.copied
end Q1.Progress.Native.Joint.Observe
