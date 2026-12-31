import O1Ballots

/-! Connect any older consumed row to the particular receipt permitting
a later wrap. No extra Ballot premise and no nearest-wrap restriction.
Both lines are projections of the same run, possibly at distinct cuts. -/
namespace Q1.Progress.Output
open Native.Joint (Ballot Permitted)
variable {B : Launch} {v : Pair.Trace B} {d : D} {r r' : R}
  {n m : Nat} {e g : Item} {x y : Clocks}

theorem Line.paidBy (h : Line v d r n e x) (z : Line v d r' m g y)
    (cold : v.state 0 = Pair.initial B)
    (c : e.point.channel = g.point.channel) (s : e.source = g.source)
    (old : e.ticket < g.ticket) (slot : e.ticket%4 = g.ticket%4) :
    ∃ issue applyAt sample request amount report vote,
      Permitted B e.point.channel (v.channel e.point.channel) d e.source g.token
        y.pack issue applyAt sample request amount ∧
      Ballot (v.channel e.point.channel) d e.source r e.ticket amount issue
        x.send x.land x.inspect x.wait report vote ∧
      x.wait < report ∧ report < vote ∧ vote < issue ∧ issue < applyAt ∧
        applyAt < sample ∧ sample ≤ y.pack ∧ e.ticket / 4 < g.ticket / 4 := by
  have age := (h.rdmaReuse z c s old slot).2
  obtain ⟨i,a,b,t,u,permit⟩ := z.permission cold (by omega)
  rw [← z.observed.locate] at old slot
  rw [← c,← s] at permit old slot
  obtain ⟨p,l,f,w,report,vote,bill⟩ := (permit.bill.rows _ old slot).2.2.2 r
  obtain ⟨hp,hl,hf,hw,_,_,hr,rv,vi⟩ := h.ballot bill
  subst p l f w
  exact ⟨i,a,b,t,u,report,vote,permit,bill,hr,rv,vi,permit.bill.actual.cover.before,
    permit.bill.actual.clocks.1,permit.bill.actual.clocks.2,age⟩

#assert_proof_axioms Line.paidBy
#print axioms Line.paidBy
end Q1.Progress.Output
