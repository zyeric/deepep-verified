import AMDeletePair
import W2Stream
import AMKernel

/-! Every real slot revisit four tickets later has two adjacent pairs.
Classify all events at this address, including deposits without a receiver.
No complete trace, endpoint, fairness or uniform issue spacing is used. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Reuse
open CommVerify.DeepEP.Normal (F XWord)
open CommVerify.EventGraph (Access)
open EveningC.SerialCut (prior lt trans irrefl)
open _root_.W2.Stream (Posting Event Place Ended date deposit take)
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)

def getPeer (e : Ended v) (w : XWord) : Event p := take p e (.x w)
def putPeer (e : Ended v) (w : XWord) : Event p := deposit p (p.done e) (.x w)

local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem dates (e : Ended v) (w : XWord) :
    date sch (getPeer p e w) e.last ∧ date sch (putPeer p e w) (p.tick e.issue) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · change Access.read ≠ .other
    decide
  · change 2 * e.last / 2 = e.last
    omega
  · change Access.write ≠ .other
    decide
  change 2 * p.tick e.issue / 2 = p.tick e.issue
  omega

theorem peerAt (e : Ended v) (w : XWord) (z : Event p)
    (loc : (sch).addr z = (sch).addr (getPeer p e w)) :
    (∃ h : p.Written, h.val.owner = e.issue.owner ∧ h.val.j % 4 = e.issue.j % 4 ∧
      (sch).time z = (2 * p.tick h.val,3)) ∨
    (∃ q : Ended v, q.issue.owner = e.issue.owner ∧ q.issue.j % 4 = e.issue.j % 4 ∧
      (sch).time z = (2 * q.last,0)) := by
  rcases z with a | b | c | d | g
  · cases loc
  · cases loc
  · rcases c with ⟨h,f⟩ | ⟨q,t⟩
    · have same : (h.val.owner,h.val.j % 4,f) = (e.issue.owner,e.issue.j % 4,F.x w) :=
        Sum.inl.inj (Sum.inr.inj (Sum.inr.inj loc))
      exact .inl ⟨h,(Prod.mk.inj same).1,(Prod.mk.inj (Prod.mk.inj same).2).1,rfl⟩
    have same : (q.issue.owner,q.issue.j % 4,t.field) = (e.issue.owner,e.issue.j % 4,F.x w) :=
      Sum.inl.inj (Sum.inr.inj (Sum.inr.inj loc))
    exact .inr ⟨q,(Prod.mk.inj same).1,(Prod.mk.inj (Prod.mk.inj same).2).1,rfl⟩
  · cases loc
  cases loc

theorem completed_le (e f : Ended v) (owner : e.issue.owner = f.issue.owner)
    (le : e.issue.j ≤ f.issue.j) : e.last ≤ f.last := by
  rcases Nat.eq_or_lt_of_le le with eq | earlier
  · exact Nat.le_of_eq (congrArg _root_.W2.Stream.Ended.last
      (e.key f (e.issue.key f.issue owner eq)))
  exact e.inOrder f owner earlier

/-- Between the two reads, a same-address event must be timed exactly
at the newer deposit. A later issue may be still in flight. -/
theorem between (e f : Ended v) (owner : e.issue.owner = f.issue.owner)
    (gap : e.issue.j + 4 = f.issue.j) (w : XWord) (z : Event p)
    (loc : (sch).addr z = (sch).addr (getPeer p e w))
    (lo : prior sch (getPeer p e w) z) (hi : prior sch z (getPeer p f w)) :
    (sch).time z = (sch).time (putPeer p f w) := by
  change lt (2 * e.last,0) ((sch).time z) at lo
  change lt ((sch).time z) (2 * f.last,0) at hi
  change (sch).time z = (2 * p.tick f.issue,3)
  rcases peerAt u cold p e w z loc with ⟨h,home,slot,clock⟩ | ⟨q,home,slot,clock⟩
  · rw [clock] at lo hi ⊢
    simp only [lt] at lo hi
    rcases Nat.lt_trichotomy h.val.j f.issue.j with before | eq | after
    · have le : h.val.j ≤ e.issue.j := by omega
      have time : p.tick h.val ≤ p.tick e.issue := by
        rcases Nat.eq_or_lt_of_le le with same|early
        · exact Nat.le_of_eq (congrArg p.tick (h.val.key e.issue home same))
        exact Nat.le_of_lt (p.ordered cold h (p.done e) home early slot)
      have := p.prior e
      omega
    · rw [h.val.key f.issue (home.trans owner) eq]
    have old := f.reuse h.val (home.trans owner).symm after (by omega)
    have start := p.lower h.val h.property
    omega
  rw [clock] at lo hi
  simp only [lt] at lo hi
  by_cases le : q.issue.j ≤ e.issue.j
  · have := completed_le q e home le
    omega
  have := completed_le f q (home.trans owner).symm (by omega)
  omega

theorem consecutive (e f : Ended v) (owner : e.issue.owner = f.issue.owner)
    (gap : e.issue.j + 4 = f.issue.j) (w : XWord) :
    Consecutive sch (getPeer p e w) (getPeer p f w) := by
  have slot : e.issue.j % 4 = f.issue.j % 4 := by omega
  have alias : (sch).addr (getPeer p e w) = (sch).addr (getPeer p f w) := by
    change (Sum.inr (Sum.inr (Sum.inl (e.issue.owner,e.issue.j % 4,F.x w))) : Place) =
      Sum.inr (Sum.inr (Sum.inl (f.issue.owner,f.issue.j % 4,F.x w)))
    rw [owner,slot]
  have left : e.last < p.tick f.issue :=
    Nat.lt_of_lt_of_le (e.reuse f.issue owner (by omega) slot) (p.lower _ (p.mature f).1)
  have step : prior sch (getPeer p e w) (putPeer p f w) :=
    .inl (Nat.mul_lt_mul_of_pos_left left (by decide : 0 < 2))
  have supply : prior sch (putPeer p f w) (getPeer p f w) :=
    .inl (Nat.mul_lt_mul_of_pos_left (p.prior f) (by decide : 0 < 2))
  refine ⟨rfl,rfl,alias,step,?_,?_⟩
  · change Adjacent sch (getPeer p e w) (putPeer p f w)
    intro z loc l r
    have eq := between u cold p e f owner gap w z loc l (trans r supply)
    unfold prior at r
    rw [eq] at r
    exact irrefl _ r
  change Adjacent sch (putPeer p f w) (getPeer p f w)
  intro z loc l r
  have atOld : (sch).addr z = (sch).addr (getPeer p e w) := loc.trans alias.symm
  have eq := between u cold p e f owner gap w z atOld (trans step l) r
  unfold prior at l
  rw [eq] at l
  exact irrefl _ l

#assert_proof_axioms dates
#assert_proof_axioms peerAt
#assert_proof_axioms completed_le
#assert_proof_axioms between
#assert_proof_axioms consecutive
#print axioms consecutive
end Q1.Progress.Output.Dispatch.Late.Night.AM.Reuse
