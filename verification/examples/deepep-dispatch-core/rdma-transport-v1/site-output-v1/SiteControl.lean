import SiteImage
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Image
variable {U B : Type} {P : Program U B Nat} {X : Execution U Nat}

-- The two supplies are values, not synchronization edges or RF.
structure Counters (a : Arena P) (X : Execution U Nat) where
  observe : Nat → U
  poll : Nat → U
  -- Positive occurrence even when no later poll observes this store.
  postAt : ∀ k, k < 64 → P.access (a.write (post k)) = .write ∧
    ¬P.initializes (a.write (post k)) ∧ P.address (a.write (post k)) = a.loc tailCell
  payAt : ∀ k, k < 64 → P.access (a.write (pay k)) = .write ∧
    ¬P.initializes (a.write (pay k)) ∧ P.address (a.write (pay k)) = a.loc head
  terminal : ¬P.release (a.write (pay 63))
  producer : ∀ k, k < 64 →
    P.writeValue (a.write (post k)) = stop k ∧ P.release (a.write (post k))
  consumer : ∀ k, k < 64 → P.writeValue (a.write (pay k)) = stop k ∧
    (k < 63 → P.release (a.write (pay k)))
  observed : ∀ j (h : j < snap.length),
    P.access (observe (j/2)) = .read ∧ P.address (observe (j/2)) = a.loc tailCell ∧
    P.acquire (observe (j/2)) ∧ X.readValue (observe (j/2)) = snap[j].tail
  sampled : ∀ j, 4 ≤ j → ∀ h : j < snap.length,
    P.access (poll (j/2)) = .read ∧ P.address (poll (j/2)) = a.loc head ∧
    P.acquire (poll (j/2)) ∧ X.readValue (poll (j/2)) = snap[j].head ∧
    P.programOrder (poll (j/2)) (a.write (post (j/2)))
  ordered : ∀ i k, i < k → P.access (a.write (post k)) = .write →
    P.programOrder (a.write (post i)) (a.write (post k))
  submit : ∀ j d, j/2 ≤ d → d < 64 → P.programOrder (observe (j/2)) (a.write (pay d))
  scope : ∀ k j, j < 128 → P.scopeCompatible (a.write (post k)) (observe (j/2))
  reverse : ∀ k j, k < 64 → j < 128 → P.scopeCompatible (a.write (pay k)) (poll (j/2))

variable {a : Arena P}

def Counters.sites (m : Counters a X) : Trace.Sites P X snap where
  tail := a.loc tailCell
  signal k := a.write (post k)
  published := by
    intro w wr eq
    rcases a.cover wr (b:=tailCell) (by decide) (by decide) eq with init|⟨t,v,rfl,addr⟩
    · exact .inl (a.cleared _ wr init (.inr eq))
    obtain ⟨k,h,rfl⟩ := signal v addr
    exact .inr ⟨k,rfl,m.producer k h⟩
  ordered := m.ordered
  observe j := m.observe (j/2)
  observed := m.observed
  compatible k j h := m.scope k j (by rwa [amount] at h)
  head := a.loc head
  ack h := a.write (pay (h/2-1))
  refunds := by
    intro w wr eq
    rcases a.cover wr (b:=head) (by decide) (by decide) eq with init|⟨t,v,rfl,addr⟩
    · exact .inl (a.cleared _ wr init (.inl eq))
    obtain ⟨k,h,rfl⟩ := returned v addr
    refine .inr ⟨stop k,?_,(m.consumer k h).1,by rw [amount];unfold refund stop;omega⟩
    rw [show stop k/2-1 = k by unfold stop;omega]
  mid h paid lt := by
    rw [amount] at lt
    exact (m.consumer _ (by omega)).2 (by omega)
  submit j h lt paid := by
    rw [amount] at paid
    unfold refund at paid
    exact m.submit j _ (by omega) (by omega)
  poll j := m.poll (j/2)
  sampled := m.sampled
  scopes h j paid hj := by
    rw [amount] at paid hj
    unfold refund at paid
    exact m.reverse _ j (by omega) hj

theorem Counters.refundAt (m : Counters a X) (ok : Consistent P X)
    (j : Nat) (lo : 4 ≤ j) (h : j < 128) :
    X.readsFrom (m.poll (j/2)) = a.write (pay (j/2-2)) ∧
    P.release (a.write (pay (j/2-2))) ∧
    X.cause (a.write (pay (j/2-2))) (m.poll (j/2)) := by
  have b := headSource groups m.sites ok j lo (by rwa [amount])
  have eq : m.sites.ack (creditAt j) = a.write (pay (j/2-2)) := by
    change a.write (pay (creditAt j/2-1)) = _
    rw [show creditAt j/2-1 = j/2-2 by unfold creditAt;omega]
  rw [eq] at b
  exact b

#assert_proof_axioms Counters.refundAt
end Image

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
