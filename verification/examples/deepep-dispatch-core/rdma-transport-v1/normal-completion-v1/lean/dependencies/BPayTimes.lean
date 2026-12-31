import BProjection

/-! The unique native payment and the payment in the F2 frame history
are clocks on the same input. No separate clock synchronization premise. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
open Extra.Fifo (applied issued)
variable {a : Input} {u : Run a} {d : D} {s : S}
variable {token pack mark issue pay read req amount q i p h v : Nat}

theorem sameBill (one : Receipt u d s token pack issue pay read req amount)
    (two : Lift.NativeTimes u d s (Input.warp token) q i p h pack mark v) :
    i = issue ∧ p = pay ∧ h = read ∧ v = amount ∧ amount = cache u d s token (pack+1) := by
  obtain ⟨_,before,stop,last⟩ := two.order
  have index : h = read := by
    have le := one.actual.clocks.2
    rcases Nat.lt_trichotomy h read with lt|eq|gt
    · exact (two.last read lt (by omega) one.sampled.1).elim
    · exact eq
    · exact (one.lastRead h gt stop two.poll.1).elim
  subst h
  have exactValue := two.poll.2.2.1.symm.trans one.sampled.2.2.1
  have full := one.precise ⟨p,before,exactValue ▸ two.arrival.1⟩
  have eq := exactValue.trans full.symm
  clear exactValue
  subst v
  have sameIssue := two.unique issue one.actual.cover.issue
  have first : Extra.Fifo.Cross (applied u d s) p (amount-1) := by
    obtain ⟨lo,hi⟩ := two.arrival.1
    exact ⟨by omega,by omega⟩
  have second : Extra.Fifo.Cross (applied u d s) pay (amount-1) := by
    obtain ⟨lo,hi⟩ := one.actual.cover.amount
    exact ⟨by omega,by omega⟩
  have hit := Extra.Fifo.once (f := applied u d s)
    (fun _ _ le => ((u.grows le).link d s).applied) first second
  exact ⟨sameIssue.symm,hit,rfl,rfl,full⟩

#assert_proof_axioms sameBill
end Q1.Progress.Native.Joint.Mapping
