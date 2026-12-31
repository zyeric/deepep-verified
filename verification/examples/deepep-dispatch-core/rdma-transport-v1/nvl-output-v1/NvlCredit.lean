import Stream

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

-- One forwarder and its single NVL consumer. Indices here count hits
-- from BOTH RDMA sources. Batch numbers include empty publications.
structure Queue (n : Nat) (p : Program E A Nat) (e : Execution E Nat) where
  tail : A
  signal : Nat → E
  upto : Nat → Nat
  batch : Nat → Nat
  locate : ∀ q, q < n → ∀ k, q < upto k → batch q ≤ k
  published : ∀ w, p.access w = .write → p.address w = tail →
    p.writeValue w = 0 ∨ ∃ k, w = signal k ∧ p.writeValue w = upto k ∧ p.release w
  ordered : ∀ i k, i < k → p.access (signal k) = .write → p.programOrder (signal i) (signal k)
  observe : Nat → E
  acquire : ∀ q, q < n → p.access (observe q) = .read ∧ p.address (observe q) = tail ∧
    p.acquire (observe q) ∧ q < e.readValue (observe q)
  compatible : ∀ k q, q < n → p.scopeCompatible (signal k) (observe q)
  head : A
  ack : Nat → E
  paid : Nat → Prop
  refunds : ∀ w, p.access w = .write → p.address w = head →
    p.writeValue w = 0 ∨ ∃ h, w = ack h ∧ p.writeValue w = h ∧ paid h ∧ h ≤ n
  -- Fulljoin uses a relaxed store on the very last chunk.
  mid : ∀ h, paid h → h < n → p.release (ack h)
  submit : ∀ q h, q < h → paid h → h ≤ n → p.programOrder (observe q) (ack h)
  poll : Nat → E
  -- The guard applies to the batch START, not to the last ticket.
  initial : Nat → Nat
  admit : ∀ j, 4 ≤ j → j < n → p.access (poll j) = .read ∧ p.address (poll j) = head ∧
    p.acquire (poll j) ∧ initial j ≤ j ∧ j < initial j + 2 ∧
    initial j + 2 ≤ e.readValue (poll j) + 4 ∧ p.programOrder (poll j) (signal (batch j))
  scopes : ∀ h j, paid h → j < n → p.scopeCompatible (ack h) (poll j)

namespace Queue
variable (a : Queue n p e) (ok : Consistent p e)
include ok

theorem acquired (q : Nat) (hq : q < n) :
    e.cause (a.signal (a.batch q)) (a.observe q) := by
  obtain ⟨rd,addr,acq,above⟩ := a.acquire q hq
  rw [ok.valueAgreement rd] at above
  rcases a.published _ (ok.rfIsWrite rd) ((ok.rfSameAddress rd).trans addr) with
      zero | ⟨k,rf,val,rel⟩
  · omega
  rw [val] at above
  have edge := ok.directSyncCausal rd rel acq (rf.symm ▸ a.compatible k q hq)
  rw [rf] at edge
  rcases Nat.lt_or_eq_of_le (a.locate q hq k above) with lt | eq
  · exact ok.causeTrans (ok.programOrderCausal (a.ordered _ _ lt (rf ▸ ok.rfIsWrite rd))) edge
  · rwa [eq]

-- If an observation came from a later credit, publishing this very
-- ticket would be a prerequisite for its own admission. No release
-- assumption on that credit is used to exclude the cycle.
theorem funded (j : Nat) (wrap : 4 ≤ j) (hj : j < n) :
    ∃ h, a.paid h ∧ h ≤ j ∧ j < h + 4 ∧ e.readsFrom (a.poll j) = a.ack h ∧
      e.readValue (a.poll j) = h ∧ p.release (a.ack h) ∧ e.cause (a.ack h) (a.poll j) := by
  obtain ⟨rd,addr,acq,_,step,room,po⟩ := a.admit j wrap hj
  have value := ok.valueAgreement rd
  rcases a.refunds _ (ok.rfIsWrite rd) ((ok.rfSameAddress rd).trans addr) with
      zero | ⟨h,rf,v,paid,bound⟩
  · omega
  have le : h ≤ j := by
    apply Nat.le_of_not_gt
    intro gt
    have pre := ok.causeTrans (ok.programOrderCausal po)
      (ok.causeTrans (a.acquired ok j hj) (ok.programOrderCausal (a.submit j h (by omega) paid bound)))
    exact ok.noFutureSource rd pre rf
  have rel := a.mid h paid (Nat.lt_of_le_of_lt le hj)
  have edge := ok.directSyncCausal rd (rf.symm ▸ rel) acq (rf.symm ▸ a.scopes h j paid hj)
  rw [rf] at edge
  exact ⟨h,paid,le,by omega,rf,value.trans v,rel,edge⟩

theorem reused (q j : Nat) (lt : q < j) (same : q % 4 = j % 4) (hj : j < n) :
    ∃ h, a.paid h ∧ q < h ∧ h ≤ j ∧ e.cause (a.ack h) (a.poll j) := by
  obtain ⟨h,paid,le,room,_,_,_,edge⟩ := a.funded ok j (by omega) hj
  exact ⟨h,paid,by omega,le,edge⟩

#assert_proof_axioms acquired
#assert_proof_axioms funded
#assert_proof_axioms reused
end Queue
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
