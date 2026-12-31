import BJournal

namespace Q1.Progress.Native.Joint.Observe
open Extra.Fifo (issued applied)
open Routed (recorded)
variable {a : Input} {u : Run a} {j : Journal}
variable {i k q t n m f h v p l N : Nat}

theorem Captures.installed (e : Captures j u)
    (inst : Installation u 0 0 q t p l f) (early : f < j.cut)
    (pair : (q = 0 ∧ t = 0) ∨ (q = 4 ∧ t = 4)) :
    Kept j u p ∧ Kept j u l ∧ Kept j u f := by
  have times := inst.order
  have rise : ((u.state p).tx 0).packed t = false := inst.pack.1
  have post := inst.pack.2
  have before := inst.marked.fresh.1
  have marked := inst.marked.fresh.2
  have pack : ((u.state p).tx 0).packed t ≠ ((u.state (p+1)).tx 0).packed t :=
    fun eq => Bool.false_ne_true (rise.symm.trans (eq.trans post))
  have release : bit q (u.state f) ≠ bit q (u.state (f+1)) :=
    fun eq => before ((present _ _).mp (eq.trans ((present _ _).mpr marked)))
  have locked : Kept j u l := by
    apply e.changed (by omega : l < j.cut) Counters.held
    intro eq
    have owner := inst.held (l+1) (Nat.lt_succ_self _) times.2
    cases (inst.acquired.2.symm.trans eq).trans owner
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨e.changed (by omega) Counters.packed0 pack,locked,e.changed early Counters.marked0 release⟩
  · exact ⟨e.changed (by omega) Counters.packed4 pack,locked,e.changed early Counters.marked4 release⟩

theorem Captures.receipt (e : Captures j u) (bill : Receipt u 0 0 t n k i h v m)
    (early : n < j.cut) :
    Kept j u k ∧ Kept j u i ∧ Kept j u h ∧
    (line u h).requested = some (v,cache u 0 0 t (n+1)) ∧
    (line u k).after.issued = m ∧ (line u i).after.applied = m := by
  have ask := bill.actual.asked
  have times := bill.actual.clocks
  have paid := bill.actual.cover
  have prior := paid.before
  have got : readCredit a (u.state h) (u.offer h) = some (v,cache u 0 0 t (n+1)) := by
    unfold readCredit
    rw [ask.asked,ask.site]
    simp [bill.actual.value]
  exact ⟨e.grew (by omega) Counters.issued paid.issue.1,
    e.grew (by omega) Counters.applied paid.amount.1,
    (e.kept (by omega : h < j.cut)).mpr (.inr (by rw [got]; intro no; contradiction)),
    got,paid.issue.2,paid.amount.2⟩

structure Payment (j : Journal) (u : Run a) (x : Stamp) : Prop where
  seen : Kept j u x.issue ∧ Kept j u x.apply ∧ Kept j u x.read ∧
    Kept j u x.pack ∧ Kept j u x.lock ∧ Kept j u x.mark
  amount : (line u x.issue).after.issued = x.amount ∧ (line u x.apply).after.applied = x.amount
  sample : (line u x.read).requested = some (x.request,(line u x.pack).after.cache4)

variable {c : D} {w : Run (recorded.slice c)} {x : Stamp}
theorem Captures.payment (e : Captures j w) (epoch : Epoch recorded c w 0 0 4 j.cut x) :
    Payment j w x := by
  have token := ticketUnique epoch.original.hit (denseFour c).1
    (epoch.original.ticket.trans (denseFour c).2.symm)
  have inst := e.installed epoch.installed epoch.marked (.inr ⟨rfl,token⟩)
  have early := epoch.aligned
  obtain ⟨k,i,h,sample,amount⟩ := e.receipt epoch.paid.bill (by omega)
  rw [token] at sample
  exact ⟨⟨k,i,h,inst⟩,amount,sample⟩

#assert_proof_axioms Captures.installed
#assert_proof_axioms Captures.receipt
#assert_proof_axioms Captures.payment
end Q1.Progress.Native.Joint.Observe
