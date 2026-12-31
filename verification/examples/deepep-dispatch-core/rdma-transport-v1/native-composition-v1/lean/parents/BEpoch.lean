import BContract

/-! A whole slot history has one payment per reuse. The covering issue
can exceed the cache, but successive generations cannot share that issue. -/
namespace Q1.Progress.Native.Joint
open Extra.Fifo (issued applied)
variable {B : Launch} {c d : D} {s : S} {u : Run (B.slice c)} {q N : Nat}

structure Stamp where
  token : Nat
  pack : Nat
  lock : Nat
  mark : Nat
  issue : Nat
  apply : Nat
  read : Nat
  request : Nat
  amount : Nat

structure Epoch (B : Launch) (c : D) (u : Run (B.slice c)) (d : D) (s : S)
    (q N : Nat) (x : Stamp) : Prop where
  reuse : 4 ≤ q
  original : Token B c d s x.token q
  installed : Installation u d s q x.token x.pack x.lock x.mark
  paid : Permitted B c u d s x.token x.pack x.issue x.apply x.read x.request x.amount
  marked : x.mark < N

variable {x y : Stamp} {q' N' : Nat}

theorem VerifiedTicket.epoch (path : VerifiedTicket B c u d s q N) (le : 4 ≤ q) :
    ∃ x, Epoch B c u d s q N x := by
  obtain ⟨t,p,l,f,lt,orig,ins,wrap⟩ := path.history
  obtain ⟨j,i,h,w,m,bill⟩ := wrap le
  exact ⟨⟨t,p,l,f,j,i,h,w,m⟩,le,orig,ins,bill,lt⟩

theorem Epoch.aligned (e : Epoch B c u d s q N x) :
    x.issue < x.apply ∧ x.apply < x.read ∧ x.read ≤ x.pack ∧
    x.pack < x.lock ∧ x.lock < x.mark ∧ x.mark < N :=
  ⟨e.paid.bill.actual.cover.before,e.paid.bill.actual.clocks.1,e.paid.bill.actual.clocks.2,
    e.installed.order.1,e.installed.order.2,e.marked⟩

theorem Epoch.unique (e : Epoch B c u d s q N x) (e' : Epoch B c u d s q N' y) : x = y := by
  cases x; cases y
  obtain ⟨a,b,c,d⟩ := e.installed.unique e'.installed
  simp only at a b c d
  subst_vars
  obtain ⟨a,b,c,d,f⟩ := e.paid.bill.unique e'.paid.bill
  simp only at a b c d f
  subst_vars
  rfl

theorem Epoch.previous (e : Epoch B c u d s q N x) (lt : q' < q) (slot : q'%4 = q%4) :
    ∃ t p l f submit deliver, t < x.token ∧
      Prior B c u d s q' x.issue x.amount t p l f submit deliver :=
  e.paid.earlier q' (by rw [e.original.ticket]; exact lt) (by rw [e.original.ticket]; exact slot)

theorem Epoch.bounds (e : Epoch B c u d s q N x)
    (cold : u.state 0 = World.initial (B.slice c)) :
    q < cache u d s x.token (x.pack+1) + 4 ∧
      cache u d s x.token (x.pack+1) ≤ x.amount ∧ x.amount ≤ q := by
  have room := e.paid.bill.actual.room
  rw [e.original.ticket] at room
  refine ⟨room,e.paid.bill.actual.cover.upper,Nat.le_of_not_gt fun bad => ?_⟩
  obtain ⟨_,_,_,_,_,path⟩ := ordered cold (e.paid.bill.actual.cover.tickets q bad 0)
  obtain ⟨_,_,_,_,early,ins⟩ := beforeSubmit cold path
  have same := (ins.unique e.installed).2.2.2
  have clocks := path.clocks
  have time := e.aligned
  omega

theorem Prior.beforeIssue {j m t p l f post arrive : Nat}
    (a : Prior B c u d s q j m t p l f post arrive) : f < post ∧ post < arrive ∧ arrive < j := by
  obtain ⟨_,_,_,_,row⟩ := a.rows 0
  have steps := row.path.clocks
  exact ⟨a.before,steps.1,by omega⟩

theorem Epoch.successive (e : Epoch B c u d s q N x) (e' : Epoch B c u d s q' N' y)
    (lt : q < q') (slot : q%4 = q'%4) :
    x.token < y.token ∧ x.mark < y.issue ∧ x.amount + 2 ≤ y.amount ∧
      x.amount < cache u d s y.token (y.pack+1) := by
  obtain ⟨_,_,_,_,_,_,less,old⟩ := e'.previous lt slot
  obtain ⟨rfl,_,_,rfl⟩ := old.install.unique e.installed
  have before := old.beforeIssue
  have clocks := e.aligned
  have next := e'.aligned
  have amount := e.paid.bill.actual.cover
  have amount' := e'.paid.bill.actual.cover
  have high : issued u d s (x.issue+1) ≤ issued u d s y.issue :=
    ((u.grows (by omega : x.issue+1 ≤ y.issue)).link d s).issued
  have ge : applied u d s (x.apply+1) ≤ applied u d s y.apply :=
    ((u.grows (by omega : x.apply+1 ≤ y.apply)).link d s).applied
  rw [amount.issue.2] at high
  rw [amount.amount.2] at ge
  exact ⟨less,by omega,Nat.le_trans (Nat.add_le_add_right high 2) amount'.threshold,
    Nat.lt_of_le_of_lt ge amount'.lower⟩

#assert_proof_axioms VerifiedTicket.epoch
#assert_proof_axioms Epoch.aligned
#assert_proof_axioms Epoch.unique
#assert_proof_axioms Epoch.previous
#assert_proof_axioms Epoch.bounds
#assert_proof_axioms Prior.beforeIssue
#assert_proof_axioms Epoch.successive
end Q1.Progress.Native.Joint
