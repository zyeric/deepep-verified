import EAForOutput
import EAInterval

/-! Exact clock alignment with the audited credit lifecycle. The native
covering event bounds a read. It is its unique logical birth precisely
when the request actually has a numerical origin. -/
namespace Q1.Progress.Evening
open Native.Joint CreditBridge CreditBridge.Lift Viability
open N9.CoordinatorWindow.Projected (activeLane)
variable {l : Launch} {v : Pair.Trace l} {n q : Nat} {c d : D} {s : S} {x : Stamp}

abbrev took (v : Pair.Trace l) (c d : D) (s : S) (x : Stamp) :=
  (v.channel c).values x.read (.credit d s) (activeLane d)

structure PaidAt (v : Pair.Trace l) (c d : D) (s : S) (x : Stamp) : Prop where
  asked : AtRead (v.channel c) x.read (.credit d s) (activeLane d)
  bound : x.apply < x.read ∧ x.read ≤ x.pack
  channel : (v.offer x.apply).channel = c
  site : (v.channel c).site x.apply = .apply d s
  amount : took v c d s x = x.amount
  birth : Birth (v.channel c) x.read (.credit d s) (activeLane d) (x.apply+1)
  unique : ∀ j, Birth (v.channel c) x.read (.credit d s) (activeLane d) j → j = x.apply+1

theorem paid_iff (epoch : Epoch l c (v.channel c) d s q n x) :
    Origin (v.channel c) x.read (.credit d s) (activeLane d) ↔ PaidAt v c d s x := by
  let u := v.channel c
  have bill := epoch.paid.bill
  have observation : took v c d s x = Native.cache u d s x.token (x.pack+1) :=
    bill.sampled.2.2.1
  have cover := bill.actual.cover
  have prior : (Word.credit d s).value (u.cut x.apply) < took v c d s x := by
    rw [observation]; exact cover.lower
  have bound : took v c d s x ≤ x.amount := by rw [observation]; exact cover.upper
  have after : (Word.credit d s).value (u.cut (x.apply+1)) = x.amount := cover.amount.2
  constructor
  · rintro ⟨j,_,seen⟩
    have later : x.apply < j := Nat.lt_of_not_ge fun le =>
      Nat.ne_of_lt (Nat.lt_of_le_of_lt (monotone u (.credit d s) le) prior) seen
    have back : x.amount ≤ took v c d s x := by
      rw [←after]
      exact Nat.le_trans (monotone u (.credit d s) later) (Nat.le_of_eq seen)
    have amount := Nat.le_antisymm bound back
    have b : Birth u x.read (.credit d s) (activeLane d) (x.apply+1) :=
      ⟨bill.actual.clocks.1,after.trans amount.symm,fun j hj =>
        Nat.lt_of_le_of_lt (monotone u _ (Nat.le_of_lt_succ hj)) prior⟩
    exact ⟨bill.sampled.2.1,bill.actual.clocks,
      (Birth.writer (v := v) (c := c) b).2.1,cover.apply,amount,b,fun _ h => h.unique b⟩
  · intro h
    exact ⟨_,h.birth.earlier,h.birth.value⟩

theorem paid (pre : Reach v n) (epoch : Epoch l c (v.channel c) d s q n x) :
    PaidAt v c d s x := by
  have bill := epoch.paid.bill
  have earlier := Nat.lt_trans epoch.installed.order.1
    (Nat.lt_trans epoch.installed.order.2 epoch.marked)
  have h := (pre _ (Nat.lt_of_le_of_lt bill.actual.clocks.2 earlier) c d).1
  exact (paid_iff epoch).mp (h.credit s _ bill.sampled.1)

/-- If the value is not historical then the *specific* covering
transition skipped it. No claim that the native interval run is unsafe. -/
theorem phantom_iff (epoch : Epoch l c (v.channel c) d s q n x) :
    ¬Origin (v.channel c) x.read (.credit d s) (activeLane d) ↔
      Interval.Skipped (v.channel c) x.read (.credit d s) (activeLane d) x.apply := by
  have bill := epoch.paid.bill
  have sampled := bill.sampled.2.2.1
  have cov := bill.actual.cover
  have low : (Word.credit d s).value ((v.channel c).cut x.apply) < took v c d s x := by
    unfold took; rw [sampled]; exact cov.lower
  have high : (Word.credit d s).value ((v.channel c).cut (x.apply+1)) = x.amount := cov.amount.2
  constructor
  · intro none
    have upper : took v c d s x ≤ x.amount := by unfold took;rw [sampled];exact cov.upper
    exact ⟨bill.actual.clocks.1,low,Nat.lt_of_le_of_ne (Nat.le_trans upper (Nat.le_of_eq high.symm))
      (fun eq => none ⟨_,bill.actual.clocks.1,eq.symm⟩)⟩
  · intro gap orig
    have p := (paid_iff epoch).mp orig
    exact Nat.ne_of_lt gap.2.2 p.birth.value.symm

theorem Delivery.ticket (h : Delivery v n) (big : 4 ≤ q) (lt : q < (l.slice c).total d s) :
    ∃ stamp, Epoch l c (v.channel c) d s q n stamp ∧ PaidAt v c d s stamp := by
  obtain ⟨stamp,e⟩ := h.history.allWraps c d s q big lt
  exact ⟨stamp,e,paid h.provider.accepted e⟩

#assert_proof_axioms paid_iff
#assert_proof_axioms paid
#assert_proof_axioms phantom_iff
#assert_proof_axioms Delivery.ticket
end Q1.Progress.Evening
