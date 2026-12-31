import BPayTimes

/-! Reader crossing and F2 store may be different events. A larger head
can be stored later. The decision itself is the same unique lane visit. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
open Extra.Fifo (report)
variable {a : Input} {u : Run a} {c d : D} {s : S} {r : R} {xs : List Lift.Global}
  {j m p l b e z poll write q k : Nat} {index : Fin (Lift.col s xs).length}

theorem rowOrder (path : Sequence u d s r q j p l b e z) (old : q < k)
    (seen : Lift.Stored u d s r write k) :
    z ≤ write ∧ report u d s r (z+1) ≤ k ∧
      (z = write ↔ report u d s r (z+1) = k) := by
  have le : z ≤ write := by
    apply Nat.le_of_not_gt
    intro lt
    have prior : report u d s r (write+1) ≤ report u d s r z :=
      ((u.grows lt).port d r).report s
    rw [seen.rise.2] at prior
    exact Nat.not_lt_of_ge (Nat.le_trans prior path.done.1) old
  have bound : report u d s r (z+1) ≤ report u d s r (write+1) :=
    ((u.grows (Nat.succ_le_succ le)).port d r).report s
  rw [seen.rise.2] at bound
  exact ⟨le,bound,fun eq => eq.symm ▸ seen.rise.2,
    fun eq => seen.unique z ⟨Nat.lt_of_le_of_lt path.done.1 path.done.2,eq⟩⟩

def JoinedBallot (u : Run a) (c d : D) (s : S) (r : R) (xs : List Lift.Global)
    (q m j : Nat) (index : Fin (Lift.col s xs).length) :=
  let votes := (Lift.col s xs).take index.val
  ∃ k i f write poll p l b e z,
    Ballot u d s r q m j p l b e z poll ∧
    ForwardCredit.Vote (CreditBridge.spec a c d s) votes r m k i ∧
    ForwardCredit.Cut (CreditBridge.spec a c d s) (votes.take i.val) r k f ∧
    write < poll ∧ Lift.During u c d write xs f.val ∧ Lift.During u c d poll xs i.val ∧
    Lift.Stored u d s r write k ∧ RangeVote u d s r poll k ∧
    Lift.Choice u d s r poll k (votes.get i).action ∧
    z ≤ write ∧ report u d s r (z+1) ≤ k ∧ (z = write ↔ report u d s r (z+1) = k)

theorem joinRow (row : Ballot u d s r q m j p l b e z poll) (less : q < m)
    (vote : Lift.Ballot u c d s r xs j m index) : JoinedBallot u c d s r xs q m j index := by
  obtain ⟨k,i,f,w,h,dec,source,prior,lt,act,whenAt,store,choice,action,round⟩ := vote
  have eq : h = poll := Nat.le_antisymm (oneVisit row.vote row.round choice lt)
    (oneVisit choice round row.vote row.decision.2)
  subst h
  exact ⟨k,i,f,w,poll,p,l,b,e,z,row,dec,source,prior,act,whenAt,store,choice,action,
    rowOrder row.path (Nat.lt_of_lt_of_le less dec.covers) store⟩

#assert_proof_axioms rowOrder
#assert_proof_axioms joinRow
end Q1.Progress.Native.Joint.Mapping
