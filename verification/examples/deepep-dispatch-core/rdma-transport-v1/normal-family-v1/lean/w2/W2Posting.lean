import W2Issue
import ECReuseAccess

/-! A logical peer deposit may be represented at issue, at the observed
fullWait, or in between. Neither the existence of a future wait nor a
physical time of visibility is presumed. -/
namespace W2.Stream
open Q1.Progress Q1.Progress.Output
open scoped Classical
variable {B : Launch} {v : Pair.Trace B}

def Issue.waiting (i : Issue v) (k : Nat) :=
  i.start < k ∧ EveningC.Reuse.Access (v.channel i.item.point.channel) i.d i.item.source
    i.r i.item.ticket .wait k

theorem Ended.waiting (e : Ended v) : e.issue.waiting e.time.wait := by
  obtain ⟨_,l⟩ := e.evidence
  exact ⟨show e.issue.item.clock < _ by rw [← l.action]; exact l.path.order.2.1, .wait l.path.wait⟩

structure Posting (v : Pair.Trace B) where
  sent : Issue v → Prop
  tick : Issue v → Nat
  lower : ∀ i, sent i → i.start ≤ tick i
  mature : ∀ e : Ended v, sent e.issue ∧ tick e.issue ≤ e.time.wait

namespace Posting

def now (v : Pair.Trace B) : Posting v where
  sent _ := True
  tick := Issue.start
  lower _ _ := Nat.le_refl _
  mature e := ⟨trivial,Nat.le_of_lt e.waiting.1⟩

noncomputable def atWait (v : Pair.Trace B) : Posting v where
  sent i := ∃ k, i.waiting k
  tick i := if h : ∃ k, i.waiting k then h.choose else 0
  lower i h := by
    rw [dite_eq_left h]
    exact Nat.le_of_lt h.choose_spec.1
  mature e := by
    have h : ∃ k, e.issue.waiting k := ⟨_,e.waiting⟩
    rw [dite_eq_left h]
    exact ⟨h,Nat.le_of_eq (h.choose_spec.2.unique e.waiting.2)⟩

/-- Whether this logical deposit has happened can be checked from the
prefix. The unused 0 for an absent event never activates a write. -/
theorem wait_iff (i : Issue v) (n : Nat) :
    ((atWait v).sent i ∧ (atWait v).tick i < n) ↔ ∃ k, k < n ∧ i.waiting k := by
  unfold atWait
  dsimp only
  constructor
  · rintro ⟨h,lt⟩
    rw [dite_eq_left h] at lt
    exact ⟨h.choose,lt,h.choose_spec⟩
  rintro ⟨k,lt,hit⟩
  have h : ∃ k, i.waiting k := ⟨k,hit⟩
  rw [dite_eq_left h,h.choose_spec.2.unique hit.2]
  exact ⟨h,lt⟩

variable (p : Posting v)

abbrev Written := { i : Issue v // p.sent i }
def done (e : Ended v) : p.Written := ⟨e.issue,(p.mature e).1⟩

theorem prior (e : Ended v) : p.tick e.issue < e.last := by
  obtain ⟨_,l⟩ := e.evidence
  have o := l.ordered
  have := (p.mature e).2
  unfold Ended.last
  omega

theorem ordered (cold : v.state 0 = Pair.initial B) (i k : p.Written)
    (owner : i.val.owner = k.val.owner) (lt : i.val.j < k.val.j)
    (slot : i.val.j%4 = k.val.j%4) : p.tick i.val < p.tick k.val := by
  obtain ⟨e,eq,earlier⟩ := i.val.recycle cold k.val owner lt slot
  exact Nat.lt_trans (show p.tick i.val < e.last by rw [← eq]; exact p.prior e)
    (Nat.lt_of_lt_of_le earlier (p.lower _ k.property))

end Posting
#assert_proof_axioms Ended.waiting
#assert_proof_axioms Posting.now
#assert_proof_axioms Posting.atWait
#assert_proof_axioms Posting.wait_iff
#assert_proof_axioms Posting.ordered
end W2.Stream
