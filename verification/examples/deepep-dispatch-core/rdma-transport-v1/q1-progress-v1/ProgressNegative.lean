import ProgressDrops

namespace Q1.Progress.Cases
open Drop

def neverDone {a : Input} (u : Run a) := ∀ i, ¬ Complete a (u.cut i)

/-- The source tail has already moved to one, but the sender coordinator
always reads zero from this one address. All other reads are current. -/
def staleOrder (i : Nat) : Attempt :=
  let k := cycle (roster one) .idle i
  ⟨k,fun _ => if k = .submit 0 0 then some 0 else none⟩

def stale := driveRun packed staleOrder

theorem tries (w) : stale.FairKind w := by
  intro k _ t active
  exact repeats .idle (listed (active t (Nat.le_refl _))) t

theorem oldValue (i) (unsent : ((stale.state i).wire 0 0).sent = 0)
    (site : stale.site i = .submit 0 0) :
    (stale.state i).asks one 0 (stale.site i) = some (.ready 0 0) ∧
    stale.values i (.ready 0 0) 0 = 0 := by
  have sample : (stale.offer i).sample 0 = some 0 := ite_eq_left site
  have ask : (stale.state i).asks one 0 (stale.site i) = some (.ready 0 0) := by
    rw [site]
    simp [World.asks,unsent,show one.total 0 0 = 1 by decide +kernel]
  refine ⟨ask,?_⟩
  change World.values _ _ _ _ _ = _
  simp only [World.values,show (stale.offer i).site = .submit 0 0 from site,sample]
  rw [site] at ask
  simp [ask]

theorem neverSent (i) : ((stale.state i).wire 0 0).sent = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [stale.next]
    simp only [World.advance,Wire.sent_credit]
    by_cases site : stale.site i = .submit 0 0
    · simp [site,Site.wire,(oldValue i ih site).2,Wire.attempt,ih]
    have off : ∀ n, (stale.site i).wire (stale.values i) 0 0 ≠ .submit n := by
      intro n
      generalize stale.site i = k at *
      cases k <;> simp [Site.wire] at site ⊢ <;> split <;> simp_all
    generalize (stale.site i).wire (stale.values i) 0 0 = op at *
    cases op with
    | rest => exact ih
    | submit => exact (off _ rfl).elim
    | deliver | apply => simp only [Wire.attempt]; split <;> exact ih

theorem withoutVisibility :
    stale.FairKind .instruction ∧ stale.FairKind .transport ∧ stale.FairKind .copy ∧
    ¬ stale.Visible ∧ neverDone stale ∧
    ∀ i, ∃ j, i ≤ j ∧ (stale.state j).asks one 0 (stale.site j) = some (.ready 0 0) ∧
      stale.values j (.ready 0 0) 0 = 0 ∧ (stale.state j).ready 0 0 = 1 := by
  have bad : neverDone stale := by
    intro i complete
    have eq := (neverSent i).symm.trans (complete.links 0 0).2.1
    exact (by decide +kernel : (0 : Nat) ≠ one.total 0 0) eq
  refine ⟨tries _,tries _,tries _,?_,bad,?_⟩
  · intro visible
    have fair : stale.Fair := ⟨tries _,visible,tries _,tries _⟩
    obtain ⟨i,h⟩ := fair.terminates
    exact bad i (h i (Nat.le_refl _))
  intro i
  have pending (j) : (stale.state j).waiting one (.submit 0 0) := by
    change ((stale.state j).wire 0 0).sent < one.total 0 0
    rw [neverSent]
    decide +kernel
  obtain ⟨j,late,offer⟩ := tries .instruction (.submit 0 0) rfl i (fun j _ => pending j)
  obtain ⟨ask,e⟩ := oldValue _ (neverSent j) offer
  have le (u : Run one) (n) : (u.state 0).ready 0 0 ≤ (u.state n).ready 0 0 :=
    ((u.grows (Nat.zero_le n)).link 0 0).ready
  have lower := le stale j
  rw [show stale.state 0 = marked from rfl] at lower
  have upper : (stale.state j).ready 0 0 ≤ one.total 0 0 :=
    ((stale.valid j).links 0 0).readyBound
  rw [sourceEdges.2.2.1] at lower
  rw [show one.total 0 0 = 1 by decide +kernel] at upper
  exact ⟨j,late,ask,e,Nat.le_antisymm upper lower⟩

def unposted := run posting (.run 0 0)

theorem withoutScheduling :
    ¬ unposted.FairKind .instruction ∧ unposted.Visible ∧ unposted.FairKind .transport ∧
    unposted.FairKind .copy ∧ neverDone unposted ∧
    ∀ i, ((unposted.state i).ports 0 0).report 0 = 1 ∧
      ((unposted.state i).ports 0 0).postedInputs = 0 := by
  have h : Missing unposted (.run 0 0) :=
    noRun posting _ _ (by exact ⟨by decide +kernel,by decide +kernel⟩)
  refine ⟨h.unfair,h.latest,h.fair _ (by decide),h.fair _ (by decide),h.stalls,?_⟩
  intro i
  induction i with
  | zero => exact ⟨by decide +kernel,by decide +kernel⟩
  | succ i ih =>
    have e := holdRun 0 0 (h.pending i) _ (unposted.values i) (h.absent i)
    rw [unposted.next]
    simp only [World.ports,Endpoint.port,e.1,e.2]
    exact ih

def noDelivery := run queued (.deliver 0 0)
def noCapture := run (routed 0) (.waitCopy 0 0)
def noCompletion := run copying (.finishRead 0 0)

theorem withoutDelivery :
    noDelivery.FairKind .instruction ∧ noDelivery.Visible ∧ ¬ noDelivery.FairKind .transport ∧
    noDelivery.FairKind .copy ∧ neverDone noDelivery ∧
    ∀ i, (noDelivery.state i).waiting one (.deliver 0 0) := by
  have h : Missing noDelivery (.deliver 0 0) :=
    noForward queued _ _ (by change sent.tails 0 0 < (sent.wire 0 0).sent; decide +kernel)
  exact ⟨h.fair _ (by decide),h.latest,h.unfair,h.fair _ (by decide),h.stalls,h.pending⟩

theorem withoutApplication :
    ∃ u : Run left, u.FairKind .instruction ∧ u.Visible ∧ ¬ u.FairKind .transport ∧
    u.FairKind .copy ∧ neverDone u ∧ (u.state 0).heads 0 0 = 0 ∧
    ∀ i, (u.state i).heads 0 0 < ((u.state i).scan 0).issued 0 := by
  obtain ⟨x,hx,zero,on⟩ := unpaid (a := left) 0 0 (by decide +kernel)
  have h := noReverse hx _ _ on
  exact ⟨_,h.fair _ (by decide),h.latest,h.unfair,h.fair _ (by decide),h.stalls,zero,h.pending⟩

theorem withoutCopies :
    ∀ u ∈ [noCapture,noCompletion], u.FairKind .instruction ∧ u.Visible ∧
      u.FairKind .transport ∧ ¬ u.FairKind .copy ∧ neverDone u := by
  intro u member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · have h : Missing noCapture (.waitCopy 0 0) :=
      noWait (routed 0) _ _ copiesAndStore.1
    exact ⟨h.fair _ (by decide),h.latest,h.fair _ (by decide),h.unfair,h.stalls⟩
  · have h : Missing noCompletion (.finishRead 0 0) :=
      noRead copying _ _ (by change (receiving.endp 0 0).copying.isSome = true; decide +kernel)
    exact ⟨h.fair _ (by decide),h.latest,h.fair _ (by decide),h.unfair,h.stalls⟩

#assert_proof_axioms withoutVisibility
#assert_proof_axioms withoutScheduling
#assert_proof_axioms withoutDelivery
#assert_proof_axioms withoutApplication
#assert_proof_axioms withoutCopies
end Q1.Progress.Cases
