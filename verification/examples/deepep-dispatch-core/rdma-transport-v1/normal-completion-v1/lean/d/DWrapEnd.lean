import DWrap

/-! Force *different* generations, not just two indices above capacity.
In each actual queue the item at merged offset nine must be the fifth
ticket from whichever source produced it. Neither ordering is chosen. -/
namespace Q1.Progress.Output.Dispatch.Wrap
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem strictly {a : Input} {u : Run a} {s : S} {d : D} {r : R} {i j t q k f : Nat}
    (left : Copy u d r s q j i) (right : Copy u d r s t k f) (lt : q < t) : j < k := by
  have earlier := crosses (monotone u d r s).2.1 left.input
    (Nat.lt_of_lt_of_eq lt (copyStep right.event).2.1.symm)
  exact Nat.lt_of_lt_of_le left.output.2 (Nat.le_trans
    (issuedMono u d r (i+1) f earlier) right.output.1)

theorem ten {n} (cut : Cut v n) (c d : D) : taken (v.channel c) d 7 n = 10 := by
  have full : taken (v.channel c) d 7 n = (B.slice c).rows d 7 :=
    ((cut.done.complete c).windows d 7).2.1
  rw [full]
  rcases two c with rfl|rfl <;> rcases two d with rfl|rfl <;> decide +kernel

theorem generations {n} (cut : Cut v n) (c d : D) :
    ∃ s e x, Column n c d s e x ∧ e.point.index = 9 ∧
      (e.ticket%4,e.ticket/4) = (0,1) ∧ (e.point.index%4,e.point.index/4) = (1,2) := by
  have inside : Consumed v d 7 n ⟨c,9⟩ := by
    change 9 < taken (v.channel c) d 7 n
    rw [ten cut]
    decide
  obtain ⟨e,act,pos⟩ := origin cut.cold inside
  obtain ⟨f,x,col⟩ := witness cut c d e.source
  have src : f.source = e.source := congrArg Prod.fst col.key
  have left := act.action
  have right := col.actual.action
  rw [pos] at left
  rw [col.channel,src,col.ticket] at right
  change Copy (v.channel c) d 7 e.source e.ticket 9 e.clock at left
  have lim := left.range
  rw [RCJoint.eightNonempty] at lim
  have upper := col.actual.consumed
  unfold Consumed at upper
  rw [col.channel,ten cut] at upper
  have ticket : e.ticket = 4 := by
    by_cases lt : e.ticket < 4
    · have tooLate := strictly left right lt
      omega
    omega
  rw [ticket] at left
  have eq := (left.sameInput right).2.symm
  exact ⟨e.source,f,x,col,eq,by rw [col.ticket],by rw [eq]⟩

#assert_proof_axioms strictly
#assert_proof_axioms ten
#assert_proof_axioms generations
#print axioms generations
end Q1.Progress.Output.Dispatch.Wrap
