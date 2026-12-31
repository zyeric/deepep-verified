import AMJoinLive

/-! A retired owner cannot log another event. This gives a strict
bound for every inspection, including those with no copy. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open EveningC.Reuse (Access)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {d c : D} {s : S} {r : R} {j i : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v}

theorem ownerBeforeEnd (done : v.Finished n) {e : N9.ForwarderBatch.Event}
    (ev : (v.channel c).event d r i = some e) : i < n := by
  apply Nat.lt_of_not_ge
  intro le
  have ended : ((v.channel c).owner d r i).retiredBit = true :=
    (((v.channel c).grows le).port d r).retired ((done.complete c).retired d r)
  have active := (((v.channel c).logged d r i).mp (by rw [ev]; rfl)).2
  exact Bool.false_ne_true (active.symm.trans ended)

theorem metadataBeforeEnd (done : v.Finished n)
    (act : Access (v.channel c) d s r j .metadata i) : i < n := by
  cases act with
  | inspect ev => exact ownerBeforeEnd done ev

theorem checkedAtEnd (z : Supplied u fit h done) (x : Checks p) :
    Live z p n (.inr x) := by
  obtain ⟨x,d,c,s,r,j,i,act,eq⟩ := x
  subst x
  exact (checkTime (p := p) u h.cold Issue.start act n).mpr (metadataBeforeEnd done act)

theorem seenAtEnd (z : Supplied u fit h done) {e : Event p} (inspect0 : Inspects e) :
    Seen z p n e :=
  ⟨.inr ⟨e,inspect0⟩,rfl,checkedAtEnd z ⟨e,inspect0⟩⟩

theorem checksAfterEnd (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (done : v.Finished n) (le : n ≤ k) (t : Issue v → Nat) (x : Checks p) :
    byCut (raw u.bytes cold p t) k x.val := by
  obtain ⟨x,d,c,s,r,j,i,act,eq⟩ := x
  subst x
  exact (checkTime (p := p) u cold t act k).mpr (Nat.lt_of_lt_of_le (metadataBeforeEnd done act) le)

#assert_proof_axioms ownerBeforeEnd
#assert_proof_axioms metadataBeforeEnd
#assert_proof_axioms checkedAtEnd
#assert_proof_axioms seenAtEnd
#assert_proof_axioms checksAfterEnd
#print axioms checkedAtEnd
#print axioms checksAfterEnd
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
